import IxCCArgument.InertSilent
import IxCCArgument.ReadClosed
import IxCCArgument.ReadingBridge
import IxCCArgument.RestrictLit
import IxCK.Kernel.Inductives.NativeInstall
import IxCK.Kernel.Inductives.NativeParts
import IxCK.Kernel.BasisA
import IxCK.Kernel.Verify.Cached.GuardsC
import IxCK.Ixon.WireCheck
import Ix.IxVM_A.Consistency.ReadsKeys

/-!
# Aligned reading and exactness bridge (`IxCCArgument.AlignedRead`)

Implements the aligned reading of an Ixon environment (storing each constant as declared, with
binder zero-ness data taken directly from the record's hashed `c.binders` section, `let`s purely
ζ-reduced, native recursor rules computed by `sumRules`, native inductive capabilities by
`nativeCapsAt`, and native structure projection tables by `structProjBodies`), proves its closure
(`readAligned_closed`) unconditionally by construction, defines IxVM's per-constant exactness
witness export (`KeptExactX`), proves the aligned bridge (`aligned_bridge_of_keptExact`) giving
`HasModel r.kenv` from IxVM's witness, and closes the stream-reader plumbing for silent records.
-/

set_option autoImplicit false

namespace IxCC.Argument

open Ix.Kernel
open IxCC.Correct (EnvReading HasModel)
open IxCC.Correct.Lit (NatKeys RefsInL)

universe u

/-! ## Pure ζ-reduction and binder plans (`binderPlanAt`) -/

/-- Pure ζ-reduction (`Expr.instantiate1Lift`): replaces every `let` by its capture-avoiding
reduct, reducing subterms bottom-up. -/
def zetaReduce : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (zetaReduce ty)
  | .sort l => .sort l
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (zetaReduce f) (zetaReduce a)
  | .lam ty b m => .lam (zetaReduce ty) (zetaReduce b) m
  | .forallE ty b m => .forallE (zetaReduce ty) (zetaReduce b) m
  | .letE _ v b _ => (zetaReduce b).instantiate1Lift (zetaReduce v) 0
  | .proj s i e => .proj s i (zetaReduce e)

private def ZetaMemoInv (m : Std.HashMap (Expr .anon) (Expr .anon)) : Prop :=
  ∀ e r, m[e]? = some r → r = zetaReduce e

private theorem ZetaMemoInv.empty : ZetaMemoInv {} := by
  intro e r h; simp at h

private theorem ZetaMemoInv.insert {m : Std.HashMap (Expr .anon) (Expr .anon)}
    (hm : ZetaMemoInv m) {e r : Expr .anon} (hr : r = zetaReduce e) :
    ZetaMemoInv (m.insert e r) := by
  intro e' r' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hbeq
    cases h
    rw [← eq_of_beq hbeq]
    exact hr
  · exact hm e' r' h

/-- Memoized pure ζ-reduction: walks shared DAG subterms at most once (`O(DAG)`). -/
def zetaReduceGo (m : Std.HashMap (Expr .anon) (Expr .anon)) :
    Expr .anon → Expr .anon × Std.HashMap (Expr .anon) (Expr .anon)
  | e@(.bvar _) => (e, m)
  | e@(.sort _) => (e, m)
  | e@(.const ..) => (e, m)
  | e@(.lit _) => (e, m)
  | e@(.fvar i ty) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p := zetaReduceGo m ty
      let r := Expr.fvar i p.1
      (r, p.2.insert e r)
  | e@(.app f a) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p1 := zetaReduceGo m f
      let p2 := zetaReduceGo p1.2 a
      let r := Expr.app p1.1 p2.1
      (r, p2.2.insert e r)
  | e@(.lam ty b mt) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p1 := zetaReduceGo m ty
      let p2 := zetaReduceGo p1.2 b
      let r := Expr.lam p1.1 p2.1 mt
      (r, p2.2.insert e r)
  | e@(.forallE ty b mt) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p1 := zetaReduceGo m ty
      let p2 := zetaReduceGo p1.2 b
      let r := Expr.forallE p1.1 p2.1 mt
      (r, p2.2.insert e r)
  | e@(.letE _ v b _) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p1 := zetaReduceGo m v
      let p2 := zetaReduceGo p1.2 b
      let r := p2.1.instantiate1Lift p1.1 0
      (r, p2.2.insert e r)
  | e@(.proj s i sub) =>
    match m[e]? with
    | some r => (r, m)
    | none =>
      let p := zetaReduceGo m sub
      let r := Expr.proj s i p.1
      (r, p.2.insert e r)

private theorem zetaReduceGo_spec :
    ∀ (e : Expr .anon) (m : Std.HashMap (Expr .anon) (Expr .anon)), ZetaMemoInv m →
      (zetaReduceGo m e).1 = zetaReduce e ∧ ZetaMemoInv (zetaReduceGo m e).2 := by
  intro e
  induction e with
  | bvar _ => intro m hm; exact ⟨rfl, hm⟩
  | sort _ => intro m hm; exact ⟨rfl, hm⟩
  | const _ _ => intro m hm; exact ⟨rfl, hm⟩
  | lit _ => intro m hm; exact ⟨rfl, hm⟩
  | fvar i ty ih =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := ih m hm
      have hr : Expr.fvar i (zetaReduceGo m ty).1 = zetaReduce (.fvar i ty) := by
        simp [zetaReduce, h1]
      exact ⟨hr, h2.insert hr⟩
  | app f a ihf iha =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := ihf m hm
      obtain ⟨h3, h4⟩ := iha _ h2
      have hr : Expr.app (zetaReduceGo m f).1 (zetaReduceGo (zetaReduceGo m f).2 a).1 =
          zetaReduce (.app f a) := by simp [zetaReduce, h1, h3]
      exact ⟨hr, h4.insert hr⟩
  | lam ty b mt iht ihb =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := iht m hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      have hr : Expr.lam (zetaReduceGo m ty).1 (zetaReduceGo (zetaReduceGo m ty).2 b).1 mt =
          zetaReduce (.lam ty b mt) := by simp [zetaReduce, h1, h3]
      exact ⟨hr, h4.insert hr⟩
  | forallE ty b mt iht ihb =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := iht m hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      have hr : Expr.forallE (zetaReduceGo m ty).1 (zetaReduceGo (zetaReduceGo m ty).2 b).1 mt =
          zetaReduce (.forallE ty b mt) := by simp [zetaReduce, h1, h3]
      exact ⟨hr, h4.insert hr⟩
  | letE t v b lm _ ihv ihb =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := ihv m hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      have hr : (zetaReduceGo (zetaReduceGo m v).2 b).1.instantiate1Lift (zetaReduceGo m v).1 0 =
          zetaReduce (.letE t v b lm) := by simp [zetaReduce, h1, h3]
      exact ⟨hr, h4.insert hr⟩
  | proj s i sub ih =>
    intro m hm
    rw [zetaReduceGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · obtain ⟨h1, h2⟩ := ih m hm
      have hr : Expr.proj s i (zetaReduceGo m sub).1 = zetaReduce (.proj s i sub) := by
        simp [zetaReduce, h1]
      exact ⟨hr, h2.insert hr⟩

/-- Memoized pure ζ-reduction, provably equal to `zetaReduce` (`zetaReduceFast_eq`). -/
def zetaReduceFast (e : Expr .anon) : Expr .anon :=
  (zetaReduceGo {} e).1

theorem zetaReduceFast_eq (e : Expr .anon) : zetaReduceFast e = zetaReduce e :=
  (zetaReduceGo_spec e {} ZetaMemoInv.empty).1

/-- A binder zero-ness datum decoded from a record's `Ixon.BinderNode`, before mapping
positional universe indices through a constant's `levelParams` (`recParam`). -/
inductive RawDatum where
  | never
  | ifAllZero (params : List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Decode a binder node from a record's binder section. Undecided sentinels, share nodes at
binders, and empty `ifAllZero` parameter lists are refused (`none`), matching IxVM's
`Convert::binder_level`. -/
def RawDatum.ofBinderNode : _root_.Ixon.BinderNode → Option RawDatum
  | .never _ => some .never
  | .zero _ => some (.ifAllZero [])
  | .ifAllZero ps _ =>
    if ps.isEmpty then none
    else some (.ifAllZero (ps.toList.map UInt64.toNat))
  | .share _ => none
  | .undecided _ => none

/-- Map a raw binder datum to `PropWhen` under the constant's level parameter list `ps`
(`Ix.Kernel.Reader.recParam`, matching IxVM's `invPosLevel` + `Level.zeronessOf`). -/
def RawDatum.toPropWhen (ps : List LevelParam) : RawDatum → PropWhen
  | .never => .never
  | .ifAllZero idxs => .ifAllZero (idxs.map (Ix.Kernel.Reader.recParam ps))

/-- Map a raw binder datum to `BinderMeta` under `ps`. -/
def RawDatum.toBinderMeta (ps : List LevelParam) (d : RawDatum) : BinderMeta :=
  { pw := d.toPropWhen ps }

/-- Index a record's binder blocks by `(shared, index, variant)` (first entry wins). -/
def binderBlockMap (blocks : Array _root_.Ixon.BinderBlock) :
    Std.HashMap (Bool × Nat × Nat) (List _root_.Ixon.BinderNode) :=
  blocks.foldl (fun m b =>
    let k := (b.shared, b.index.toNat, b.variant.toNat)
    if m.contains k then m else m.insert k b.nodes.toList) {}

/-- Whether an `Ixon.Expr` contains a binder (directly or through sharing entries below `bound`),
using the precomputed `binderfulEntries` array. -/
def needsBinderUnder (full : Array Bool) (bound : Nat) : _root_.Ixon.Expr → Bool
  | .lam _ _ | .all _ _ => true
  | .app f a => needsBinderUnder full bound f || needsBinderUnder full bound a
  | .prj _ _ e => needsBinderUnder full bound e
  | .letE _ _ ty v b =>
    needsBinderUnder full bound ty || needsBinderUnder full bound v ||
      needsBinderUnder full bound b
  | .share idx =>
    if idx.toNat < bound then full[idx.toNat]?.getD false else false
  | _ => false

/-- Pure pre-order consumption of a record's binder section, matching IxVM's
`Convert::convert_annotated` and `Ingress.binderPlanStep`. Refuses undecided nodes, missing
blocks, wrong node kinds, and leftover nodes in shared entries. -/
def binderPlanStep (blocks : Std.HashMap (Bool × Nat × Nat) (List _root_.Ixon.BinderNode))
    (sharing : Array _root_.Ixon.Expr) (full : Array Bool) (bound : Nat)
    (expr : _root_.Ixon.Expr) (nodes : List _root_.Ixon.BinderNode) :
    Option (List RawDatum × List _root_.Ixon.BinderNode) :=
  match expr with
  | .lam dom body | .all dom body => do
    let node :: rest := nodes | none
    let d ← RawDatum.ofBinderNode node
    let (domPlan, afterDom) ← if needsBinderUnder full bound dom then
      binderPlanStep blocks sharing full bound dom rest else some ([], rest)
    let (bodyPlan, afterBody) ← if needsBinderUnder full bound body then
      binderPlanStep blocks sharing full bound body afterDom else some ([], afterDom)
    pure (d :: (domPlan ++ bodyPlan), afterBody)
  | .app f a => do
    let (fPlan, afterF) ← if needsBinderUnder full bound f then
      binderPlanStep blocks sharing full bound f nodes else some ([], nodes)
    let (aPlan, afterA) ← if needsBinderUnder full bound a then
      binderPlanStep blocks sharing full bound a afterF else some ([], afterF)
    pure (fPlan ++ aPlan, afterA)
  | .letE _ _ ty v b => do
    let (tyPlan, afterTy) ← if needsBinderUnder full bound ty then
      binderPlanStep blocks sharing full bound ty nodes else some ([], nodes)
    let (vPlan, afterV) ← if needsBinderUnder full bound v then
      binderPlanStep blocks sharing full bound v afterTy else some ([], afterTy)
    let (bPlan, afterB) ← if needsBinderUnder full bound b then
      binderPlanStep blocks sharing full bound b afterV else some ([], afterV)
    pure ((tyPlan ++ vPlan) ++ bPlan, afterB)
  | .prj _ _ inner => binderPlanStep blocks sharing full bound inner nodes
  | .share idx => do
    if _h : idx.toNat < bound then
      let entry ← sharing[idx.toNat]?
      let .share variant :: rest := nodes | none
      let entryNodes ← blocks[(true, idx.toNat, variant.toNat)]?
      let (plan, afterEntry) ← binderPlanStep blocks sharing full idx.toNat entry entryNodes
      match afterEntry with
      | [] => pure (plan, rest)
      | _ => none
    else none
  | _ => none
termination_by (bound, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Extract the flat binder datum plan for root `root` of a record `c`, given precomputed
`blocks` and `full`. -/
def binderRootPlanWith (blocks : Std.HashMap (Bool × Nat × Nat) (List _root_.Ixon.BinderNode))
    (sharing : Array _root_.Ixon.Expr) (full : Array Bool) (root : Nat)
    (expr : _root_.Ixon.Expr) : Option (List RawDatum) := do
  let bound := sharing.size
  if needsBinderUnder full bound expr then
    let nodes ← blocks[(false, root, 0)]?
    let (plan, remaining) ← binderPlanStep blocks sharing full bound expr nodes
    match remaining with
    | [] => pure plan
    | _ => none
  else pure []

/-- Extract the flat binder datum plan for root `root` of a record `c`. -/
def binderRootPlan (c : _root_.Ixon.Constant) (root : Nat) (expr : _root_.Ixon.Expr) :
    Option (List RawDatum) :=
  binderRootPlanWith (binderBlockMap c.binders) c.sharing (_root_.Ixon.binderfulEntries c.sharing)
    root expr

/-- Number of root expressions contributed by a mutual-block member (matching IxVM's
`Convert::mut_const_roots` and `Ixon.ConstantInfo.binderRoots`). -/
def mutConstRoots : _root_.Ixon.MutConst → Nat
  | .defn _ => 2
  | .indc ind => ind.ctors.size + 1
  | .recr r => r.rules.size + 1

/-- Index of member `idx`'s first root in a `muts` block (matching `Convert::muts_root_offset`). -/
def mutsRootOffset (ms : List _root_.Ixon.MutConst) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    match ms with
    | [] => 0
    | m :: rest => mutConstRoots m + mutsRootOffset rest n

/-- Structural metadata of an inductive member extracted from its block record, sufficient to
compute `nativeCapsAt` without scanning the whole environment. -/
structure IndMeta where
  nP : Nat
  nIdx : Nat
  /-- For a single-constructor inductive, `(ctorAddr block idx 0, numFields)`. -/
  singleCtor? : Option (_root_.Address × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The binder plan of one constant, extracted purely from its record in a store. -/
inductive ConstPlan where
  | axio (ty : List RawDatum)
  | defn (ty val : List RawDatum)
  | ind (ty : List RawDatum) (imeta : IndMeta)
  | ctor (ty : List RawDatum)
  | recr (ty : List RawDatum) (rules : List (List RawDatum))
  deriving DecidableEq, Repr, Inhabited

/-- **Extract the binder plan of the constant at address `a` from `store`** (pure function of
`store` and `a`). Handles standalone records and block-member / constructor projection records. -/
def binderPlanAt (store : Ix.Kernel.Reader.Store) (a : _root_.Address) : Option ConstPlan := do
  let c ← store a
  match c.info with
  | .defn d =>
    let blocks := binderBlockMap c.binders
    let full := _root_.Ixon.binderfulEntries c.sharing
    let ty ← binderRootPlanWith blocks c.sharing full 0 d.typ
    let val ← binderRootPlanWith blocks c.sharing full 1 d.value
    pure (.defn ty val)
  | .axio ax =>
    let ty ← binderRootPlan c 0 ax.typ
    pure (.axio ty)
  | .quot q =>
    let ty ← binderRootPlan c 0 q.typ
    pure (.axio ty)
  | .recr rc =>
    let blocks := binderBlockMap c.binders
    let full := _root_.Ixon.binderfulEntries c.sharing
    let ty ← binderRootPlanWith blocks c.sharing full 0 rc.typ
    let rls ← rc.rules.toList.zipIdx.mapM fun (ru, j) =>
      binderRootPlanWith blocks c.sharing full (1 + j) ru.rhs
    pure (.recr ty rls)
  | .dPrj p =>
    let cb ← store p.block
    let .muts ms := cb.info | none
    let some (.defn d) := ms[p.idx.toNat]? | none
    let blocks := binderBlockMap cb.binders
    let full := _root_.Ixon.binderfulEntries cb.sharing
    let base := mutsRootOffset ms.toList p.idx.toNat
    let ty ← binderRootPlanWith blocks cb.sharing full base d.typ
    let val ← binderRootPlanWith blocks cb.sharing full (base + 1) d.value
    pure (.defn ty val)
  | .iPrj p =>
    let cb ← store p.block
    let .muts ms := cb.info | none
    let some (.indc ind) := ms[p.idx.toNat]? | none
    let blocks := binderBlockMap cb.binders
    let full := _root_.Ixon.binderfulEntries cb.sharing
    let base := mutsRootOffset ms.toList p.idx.toNat
    let ty ← binderRootPlanWith blocks cb.sharing full base ind.typ
    let singleCtor? :=
      if ind.ctors.size == 1 then
        ind.ctors[0]?.map fun ct =>
          (IxVM.Consistency.ctorAddr p.block p.idx.toNat 0, ct.fields.toNat)
      else none
    pure (.ind ty ⟨ind.params.toNat, ind.indices.toNat, singleCtor?⟩)
  | .cPrj p =>
    let cb ← store p.block
    let .muts ms := cb.info | none
    let some (.indc ind) := ms[p.idx.toNat]? | none
    let ct ← ind.ctors[p.cidx.toNat]?
    let blocks := binderBlockMap cb.binders
    let full := _root_.Ixon.binderfulEntries cb.sharing
    let base := mutsRootOffset ms.toList p.idx.toNat + 1 + p.cidx.toNat
    let ty ← binderRootPlanWith blocks cb.sharing full base ct.typ
    pure (.ctor ty)
  | .rPrj p =>
    let cb ← store p.block
    let .muts ms := cb.info | none
    let some (.recr rc) := ms[p.idx.toNat]? | none
    let blocks := binderBlockMap cb.binders
    let full := _root_.Ixon.binderfulEntries cb.sharing
    let base := mutsRootOffset ms.toList p.idx.toNat
    let ty ← binderRootPlanWith blocks cb.sharing full base rc.typ
    let rls ← rc.rules.toList.zipIdx.mapM fun (ru, j) =>
      binderRootPlanWith blocks cb.sharing full (base + 1 + j) ru.rhs
    pure (.recr ty rls)
  | .muts _ => none

/-! ## Applying a binder plan (`applyBinderPlan`, `alignExpr`, `alignCI`) -/

/-- Apply a positional binder plan while retaining `let` nodes (so `zetaReduce` can be composed
separately). -/
def applyRawBinderPlan (ps : List LevelParam) :
    Expr .anon → List RawDatum → Option (Expr .anon × List RawDatum)
  | .bvar i, ds => some (.bvar i, ds)
  | .fvar i ty, ds => do
    let (ty', ds') ← applyRawBinderPlan ps ty ds
    pure (.fvar i ty', ds')
  | .sort l, ds => some (.sort l, ds)
  | .const n us, ds => some (.const n us, ds)
  | .lit l, ds => some (.lit l, ds)
  | .app f a, ds => do
    let (f', ds1) ← applyRawBinderPlan ps f ds
    let (a', ds2) ← applyRawBinderPlan ps a ds1
    pure (.app f' a', ds2)
  | .lam ty b _, d :: ds => do
    let (ty', ds1) ← applyRawBinderPlan ps ty ds
    let (b', ds2) ← applyRawBinderPlan ps b ds1
    pure (.lam ty' b' (d.toBinderMeta ps), ds2)
  | .lam _ _ _, [] => none
  | .forallE ty b _, d :: ds => do
    let (ty', ds1) ← applyRawBinderPlan ps ty ds
    let (b', ds2) ← applyRawBinderPlan ps b ds1
    pure (.forallE ty' b' (d.toBinderMeta ps), ds2)
  | .forallE _ _ _, [] => none
  | .letE ty v b m, ds => do
    let (ty', ds1) ← applyRawBinderPlan ps ty ds
    let (v', ds2) ← applyRawBinderPlan ps v ds1
    let (b', ds3) ← applyRawBinderPlan ps b ds2
    pure (.letE ty' v' b' m, ds3)
  | .proj s i e, ds => do
    let (e', ds') ← applyRawBinderPlan ps e ds
    pure (.proj s i e', ds')

/-- Apply a positional binder plan and ζ-reduce every `let` (`instantiate1Lift`), matching
IxVM's `Ingress.applyBinderTrace`. -/
def applyBinderPlan (ps : List LevelParam) :
    Expr .anon → List RawDatum → Option (Expr .anon × List RawDatum)
  | .bvar i, ds => some (.bvar i, ds)
  | .fvar i ty, ds => do
    let (ty', ds') ← applyBinderPlan ps ty ds
    pure (.fvar i ty', ds')
  | .sort l, ds => some (.sort l, ds)
  | .const n us, ds => some (.const n us, ds)
  | .lit l, ds => some (.lit l, ds)
  | .app f a, ds => do
    let (f', ds1) ← applyBinderPlan ps f ds
    let (a', ds2) ← applyBinderPlan ps a ds1
    pure (.app f' a', ds2)
  | .lam ty b _, d :: ds => do
    let (ty', ds1) ← applyBinderPlan ps ty ds
    let (b', ds2) ← applyBinderPlan ps b ds1
    pure (.lam ty' b' (d.toBinderMeta ps), ds2)
  | .lam _ _ _, [] => none
  | .forallE ty b _, d :: ds => do
    let (ty', ds1) ← applyBinderPlan ps ty ds
    let (b', ds2) ← applyBinderPlan ps b ds1
    pure (.forallE ty' b' (d.toBinderMeta ps), ds2)
  | .forallE _ _ _, [] => none
  | .letE ty v b _, ds => do
    let (_, ds1) ← applyBinderPlan ps ty ds
    let (v', ds2) ← applyBinderPlan ps v ds1
    let (b', ds3) ← applyBinderPlan ps b ds2
    pure (b'.instantiate1Lift v' 0, ds3)
  | .proj s i e, ds => do
    let (e', ds') ← applyBinderPlan ps e ds
    pure (.proj s i e', ds')

/-- `applyBinderPlan` is `applyRawBinderPlan` followed by pure `zetaReduce`. -/
theorem applyBinderPlan_eq_zetaReduce (ps : List LevelParam) :
    ∀ (e : Expr .anon) (ds : List RawDatum),
      applyBinderPlan ps e ds = (applyRawBinderPlan ps e ds).map fun (e', rest) => (zetaReduce e', rest)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar i ty, ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps ty ds]
    cases applyRawBinderPlan ps ty ds <;> rfl
  | .app f a, ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps f ds]
    cases applyRawBinderPlan ps f ds with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind, Option.bind_some, applyBinderPlan_eq_zetaReduce ps a p.2]
      cases applyRawBinderPlan ps a p.2 <;> rfl
  | .lam ty b _, [] => rfl
  | .lam ty b _, d :: ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps ty ds]
    cases applyRawBinderPlan ps ty ds with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind, Option.bind_some, applyBinderPlan_eq_zetaReduce ps b p.2]
      cases applyRawBinderPlan ps b p.2 <;> rfl
  | .forallE ty b _, [] => rfl
  | .forallE ty b _, d :: ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps ty ds]
    cases applyRawBinderPlan ps ty ds with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind, Option.bind_some, applyBinderPlan_eq_zetaReduce ps b p.2]
      cases applyRawBinderPlan ps b p.2 <;> rfl
  | .letE ty v b m, ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps ty ds]
    cases applyRawBinderPlan ps ty ds with
    | none => rfl
    | some p1 =>
      simp only [Option.map_some, bind, Option.bind_some, applyBinderPlan_eq_zetaReduce ps v p1.2]
      cases applyRawBinderPlan ps v p1.2 with
      | none => rfl
      | some p2 =>
        simp only [Option.map_some, Option.bind_some, applyBinderPlan_eq_zetaReduce ps b p2.2]
        cases applyRawBinderPlan ps b p2.2 <;> rfl
  | .proj s i e, ds => by
    simp only [applyBinderPlan, applyRawBinderPlan, applyBinderPlan_eq_zetaReduce ps e ds]
    cases applyRawBinderPlan ps e ds <;> rfl

/-- Align a single expression under level parameters `ps` and binder plan `plan`: every datum in
`plan` must be consumed. -/
def alignExpr (ps : List LevelParam) (plan : List RawDatum) (e : Expr .anon) : Option (Expr .anon) :=
  match applyBinderPlan ps e plan with
  | some (e', []) => some e'
  | _ => none

/-- Compute native inductive capabilities (`nativeCapsAt`) for an aligned inductive type former
`cvT`, using `IndMeta` and looking up its single constructor (when any) in `find?`. -/
def alignIndCaps (t : RoleTable) (imeta : IndMeta)
    (find? : Key .anon → Option (ConstantInfo .anon)) (cvT : ConstantVal .anon) : IndCaps .anon :=
  match imeta.singleCtor? with
  | none => {}
  | some (ctorA, nF) =>
    let ctorKey := IxVM.Consistency.keyOf t ctorA
    let resSort : Level :=
      match cvT.type.stripPis (imeta.nP + imeta.nIdx) with
      | some (_, .sort s) => s
      | _ => .zero
    let isProp := Level.isZero resSort
    let isRec : Bool :=
      match find? ctorKey with
      | some (.ctorInfo cvC _ _) =>
        match recCtorKinds cvT.name cvT.levelParams imeta.nP imeta.nIdx (cvC, nF) with
        | some ks => nativeIsRec [ks]
        | none => false
      | _ => false
    { eta := imeta.nIdx == 0 && !isProp && !isRec
      etaCtor := some ctorKey
      etaParams := imeta.nP
      etaFields := nF
      unitlike := imeta.nIdx == 0 && nF == 0
      unitParams := imeta.nP
      ruleK := nF == 0 && isProp
      sortZ := Level.zeronessOf resSort }

/-- Align a native recursor's rules using `sumRules`-equivalent rule bits (`recRulePlain`,
`paramsBlind := true`, `recRuleBits`), looking up each constructor in `find?`. -/
def alignRecRules (find? : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (lps : List LevelParam) (mI rP : Nat) (recTy : Expr .anon) :
    List (RecRule .anon) → List (List RawDatum) → Option (List (RecRule .anon))
  | [], [] => some []
  | rl :: rls, p :: ps =>
    match alignExpr lps p rl.rhs, find? rl.ctor with
    | some rhs', some (.ctorInfo cvC nP _) =>
      let rl' := recRuleBits find? recName
        { ctor := rl.ctor, nfields := rl.nfields, ctorParams := nP,
          fire := if Expr.recRulePlain recTy mI rP nP cvC.levelParams then .plain else .inert,
          rhs := rhs', paramsBlind := true }
      match alignRecRules find? recName lps mI rP recTy rls ps with
      | some rest => some (rl' :: rest)
      | none => none
    | _, _ => none
  | _, _ => none

/-- `alignRecRules` agrees with `Ix.Kernel.sumRules` when every rule's constructor is stored in
`find?` with the block's parameter count and rule field count. -/
theorem alignRecRules_eq_sumRules {find? : Key .anon → Option (ConstantInfo .anon)}
    {recName : Key .anon} {lps : List LevelParam} {nP mI rP : Nat} {recTy : Expr .anon} :
    ∀ {rules : List (RecRule .anon)} {plans : List (List RawDatum)}
      {ctors : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)}
      {out : List (RecRule .anon)},
      alignRecRules find? recName lps mI rP recTy rules plans = some out →
      rules.length = ctors.length →
      rhss.length = rules.length →
      (∀ (j : Nat) (rl : RecRule .anon) (c : ConstantVal .anon × Nat) (p : List RawDatum)
          (rhs' : Expr .anon),
        rules[j]? = some rl → ctors[j]? = some c → plans[j]? = some p → rhss[j]? = some rhs' →
        c.1.name = rl.ctor ∧ c.2 = rl.nfields ∧
        find? rl.ctor = some (.ctorInfo c.1 nP c.2) ∧
        alignExpr lps p rl.rhs = some rhs') →
      out = sumRules find? recName nP mI rP recTy ctors rhss := by
  intro rules
  induction rules with
  | nil =>
    intro plans ctors rhss out h hlc hlr _
    cases plans with
    | nil =>
      cases ctors with
      | nil =>
        cases rhss with
        | nil =>
          simp only [alignRecRules, Option.some.injEq] at h
          subst h; rfl
        | cons _ _ => simp at hlr
      | cons _ _ => simp at hlc
    | cons _ _ => simp [alignRecRules] at h
  | cons rl rls ih =>
    intro plans ctors rhss out h hlc hlr hall
    cases plans with
    | nil => simp [alignRecRules] at h
    | cons p ps =>
      cases ctors with
      | nil => simp at hlc
      | cons c cs =>
        cases rhss with
        | nil => simp at hlr
        | cons rhs' rhss' =>
          have h0 := hall 0 rl c p rhs' rfl rfl rfl rfl
          obtain ⟨hname, hnf, hfind, hal⟩ := h0
          simp only [alignRecRules, hal, hfind] at h
          cases hrest : alignRecRules find? recName lps mI rP recTy rls ps with
          | none => rw [hrest] at h; cases h
          | some rest =>
            rw [hrest] at h
            simp only [Option.some.injEq] at h
            subst h
            have hih := ih hrest (by simpa using hlc) (by simpa using hlr)
              (fun j rl' c' p' r' h1 h2 h3 h4 => hall (j + 1) rl' c' p' r' h1 h2 h3 h4)
            simp only [sumRules, hname, hnf, hih]

/-- **Align a declared constant `ci₀`** using its binder plan `plan?` and lookup environment `env`:
binder data from `plan?` with lets ζ-reduced; for inductives, `nativeCapsAt` (`alignIndCaps`);
for recursors, `sumRules` (`alignRecRules`). -/
def alignCI (t : RoleTable) (plan? : Option ConstPlan) (env : Env .anon)
    (ci₀ : ConstantInfo .anon) : Option (ConstantInfo .anon) :=
  match plan?, ci₀ with
  | some (.axio pTy), .axiomInfo cv =>
    match alignExpr cv.levelParams pTy cv.type with
    | some ty' => some (.axiomInfo ⟨cv.name, cv.levelParams, ty'⟩)
    | none => none
  | some (.defn pTy _), .axiomInfo cv =>
    match alignExpr cv.levelParams pTy cv.type with
    | some ty' => some (.axiomInfo ⟨cv.name, cv.levelParams, ty'⟩)
    | none => none
  | some (.defn pTy pVal), .defnInfo cv val hint =>
    match alignExpr cv.levelParams pTy cv.type, alignExpr cv.levelParams pVal val with
    | some ty', some val' => some (.defnInfo ⟨cv.name, cv.levelParams, ty'⟩ val' hint)
    | _, _ => none
  | some (.defn pTy pVal), .thmInfo cv val =>
    match alignExpr cv.levelParams pTy cv.type, alignExpr cv.levelParams pVal val with
    | some ty', some val' => some (.thmInfo ⟨cv.name, cv.levelParams, ty'⟩ val')
    | _, _ => none
  | some (.ind pTy imeta), .indInfo cv _ =>
    match alignExpr cv.levelParams pTy cv.type with
    | some ty' =>
      let cv' : ConstantVal .anon := ⟨cv.name, cv.levelParams, ty'⟩
      some (.indInfo cv' (alignIndCaps t imeta env.find? cv'))
    | none => none
  | some (.ctor pTy), .ctorInfo cv nP nF =>
    match alignExpr cv.levelParams pTy cv.type with
    | some ty' => some (.ctorInfo ⟨cv.name, cv.levelParams, ty'⟩ nP nF)
    | none => none
  | some (.recr pTy pRules), .recInfo cv mI rP rules =>
    match alignExpr cv.levelParams pTy cv.type with
    | some ty' =>
      match alignRecRules env.find? cv.name cv.levelParams mI rP ty' rules pRules with
      | some rules' => some (.recInfo ⟨cv.name, cv.levelParams, ty'⟩ mI rP rules')
      | none => none
    | none => none
  | _, _ => none

theorem alignCI_name {t : RoleTable} {plan? : Option ConstPlan} {env : Env .anon}
    {ci₀ ci : ConstantInfo .anon} (h : alignCI t plan? env ci₀ = some ci) :
    ci.name = ci₀.name := by
  unfold alignCI at h
  cases plan? with
  | none => cases h
  | some plan =>
    cases ci₀ <;> cases plan <;> dsimp only at h
    all_goals first
      | cases h
      | (cases h1 : alignExpr _ _ _ with
         | none => rw [h1] at h; cases h
         | some ty' =>
           rw [h1] at h; try dsimp only at h
           first
             | (cases h; rfl)
             | (cases h2 : alignExpr _ _ _ with
                | none => rw [h2] at h; cases h
                | some v' => rw [h2] at h; cases h; rfl)
             | (cases h2 : alignRecRules _ _ _ _ _ _ _ _ with
                | none => rw [h2] at h; cases h
                | some rs' => rw [h2] at h; cases h; rfl))

/-! ## Aligned projection tables (`alignedTableOf`, `AlignedTable`, `HasAlignedTables`) -/

/-- Pure aligned projection table for a native single-constructor index-free inductive `cvT` with
constructor `cvC`. Sets conservative guard levels `.succ .zero` (never zero), needing no type
inference and transporting soundly from any `AlignedTable`. -/
def alignedTableOf (cvT cvC : ConstantVal .anon) (nP nF : Nat) : Option (ProjTable .anon) :=
  match cvT.type.stripPis nP with
  | some (_, .sort resSort) =>
    match structProjBodies cvT.name nP nF cvC.type with
    | some bodies =>
      if bodies.size = nF then
        some ⟨cvT.name, cvT.levelParams, nP, cvC.name, nF, resSort, bodies,
          List.replicate nF (.succ .zero), 1⟩
      else none
    | none => none
  | _ => none

/-- **`tbl` is an aligned native projection table in `env`**: matches every pure field of the
stored 1-constructor index-free structure (offset `1`, `structProjBodies`, `resSort`), leaving
`guards` unconstrained (a model reads `guards` only in the `Prop`-projection guard premise). -/
def AlignedTable (env : Env .anon) (tbl : ProjTable .anon) : Prop :=
  ∃ (cvT : ConstantVal .anon) (capsT : IndCaps .anon) (cvC : ConstantVal .anon)
    (bs : List (Expr .anon × BinderMeta)),
    env.find? tbl.structName = some (.indInfo cvT capsT) ∧
    reservedBasisNames.contains tbl.structName = false ∧
    capsT.etaCtor = some tbl.ctor ∧
    capsT.etaParams = tbl.numParams ∧
    capsT.etaFields = tbl.numFields ∧
    env.find? tbl.ctor = some (.ctorInfo cvC tbl.numParams tbl.numFields) ∧
    tbl.levelParams = cvT.levelParams ∧
    cvT.type.stripPis tbl.numParams = some (bs, .sort tbl.structSort) ∧
    structProjBodies tbl.structName tbl.numParams tbl.numFields cvC.type = some tbl.bodies ∧
    tbl.bodies.size = tbl.numFields ∧
    tbl.off = 1

/-- Every non-basis native 1-constructor index-free structure in `claimedEnv env` has an
`AlignedTable` stored in `claimedEnv env` (what IxVM's `checkNativeTable` installs). -/
def HasAlignedTables (env : Env .anon) : Prop :=
  ∀ (T C : Key .anon) (cvT : ConstantVal .anon) (capsT : IndCaps .anon)
    (cvC : ConstantVal .anon) (bs : List (Expr .anon × BinderMeta)) (resSort : Level)
    (bodies : Array (Expr .anon)),
    (IxVM.Consistency.claimedEnv env).find? T = some (.indInfo cvT capsT) →
    reservedBasisNames.contains T = false →
    capsT.etaCtor = some C →
    (IxVM.Consistency.claimedEnv env).find? C =
      some (.ctorInfo cvC capsT.etaParams capsT.etaFields) →
    cvT.type.stripPis capsT.etaParams = some (bs, .sort resSort) →
    structProjBodies T capsT.etaParams capsT.etaFields cvC.type = some bodies →
    bodies.size = capsT.etaFields →
    ∃ tbl, (IxVM.Consistency.claimedEnv env).find? (projTableName T) = some (.projInfo tbl) ∧
      AlignedTable (IxVM.Consistency.claimedEnv env) tbl

/-! ## IxVM's exactness export (`KeptExactX`) -/

/-- **IxVM's witness stores each claimed constant as the aligned reading would**: every constant of
`claimedEnv envR` is an aligned projection table, a pinned basis constant, or `alignCI` of what
its record in `storeOver E₀ R` declares under `ReadsIn`, and every native structure in
`claimedEnv envR` has its aligned projection table. -/
def KeptExactX : WitnessProp := fun _calls t R _envT _seeds E₀ envR =>
  (∀ ci ∈ (IxVM.Consistency.claimedEnv envR).consts,
    (∃ tbl, ci = .projInfo tbl ∧ AlignedTable (IxVM.Consistency.claimedEnv envR) tbl) ∨
    IxVM.Consistency.PinnedBasis ci ∨
    ∃ a ci₀, IxVM.Consistency.ReadsIn t (IxVM.Consistency.storeOver E₀ R)
        (IxVM.Consistency.blobOver E₀ R) a ci₀ ∧
      alignCI t (binderPlanAt (IxVM.Consistency.storeOver E₀ R) a)
        (IxVM.Consistency.claimedEnv envR) ci₀ = some ci) ∧
  HasAlignedTables envR

/-! ## The aligned reading (`readAligned`) and unconditional closure (`readAligned_closed`) -/

/-- Precomputed per-record binder-section index, built once per record (so all members of a mutual
block share one `binderBlockMap` and one `binderfulEntries` array). -/
structure RecordCtx where
  sharing : Array _root_.Ixon.Expr
  blocks : Std.HashMap (Bool × Nat × Nat) (List _root_.Ixon.BinderNode)
  full : Array Bool

def RecordCtx.ofConstant (c : _root_.Ixon.Constant) : RecordCtx :=
  { sharing := c.sharing
    blocks := binderBlockMap c.binders
    full := _root_.Ixon.binderfulEntries c.sharing }

/-- DAG-preserving lockstep application of a record's binder section directly onto `eK : Expr .anon`,
memoizing each `(shareIdx, variant)` block at most once so sharing DAGs stay `O(DAG)` in time and
space (avoiding exponential tree expansion). -/
def applyRawRootStep (ps : List LevelParam)
    (blocks : Std.HashMap (Bool × Nat × Nat) (List _root_.Ixon.BinderNode))
    (sharing : Array _root_.Ixon.Expr) (full : Array Bool) (bound : Nat)
    (ix : _root_.Ixon.Expr) (eK : Expr .anon) (nodes : List _root_.Ixon.BinderNode)
    (memo : Std.HashMap (Nat × Nat) (Expr .anon)) :
    Option (Expr .anon × List _root_.Ixon.BinderNode × Std.HashMap (Nat × Nat) (Expr .anon)) :=
  match ix with
  | .lam dom body =>
    match eK, nodes with
    | .lam ty b _, node :: rest => do
      let d ← RawDatum.ofBinderNode node
      let (ty', n1, m1) ←
        if needsBinderUnder full bound dom then
          applyRawRootStep ps blocks sharing full bound dom ty rest memo
        else some (ty, rest, memo)
      let (b', n2, m2) ←
        if needsBinderUnder full bound body then
          applyRawRootStep ps blocks sharing full bound body b n1 m1
        else some (b, n1, m1)
      pure (.lam ty' b' (d.toBinderMeta ps), n2, m2)
    | _, _ => none
  | .all dom body =>
    match eK, nodes with
    | .forallE ty b _, node :: rest => do
      let d ← RawDatum.ofBinderNode node
      let (ty', n1, m1) ←
        if needsBinderUnder full bound dom then
          applyRawRootStep ps blocks sharing full bound dom ty rest memo
        else some (ty, rest, memo)
      let (b', n2, m2) ←
        if needsBinderUnder full bound body then
          applyRawRootStep ps blocks sharing full bound body b n1 m1
        else some (b, n1, m1)
      pure (.forallE ty' b' (d.toBinderMeta ps), n2, m2)
    | _, _ => none
  | .app f a =>
    match eK with
    | .app fK aK => do
      let (f', n1, m1) ←
        if needsBinderUnder full bound f then
          applyRawRootStep ps blocks sharing full bound f fK nodes memo
        else some (fK, nodes, memo)
      let (a', n2, m2) ←
        if needsBinderUnder full bound a then
          applyRawRootStep ps blocks sharing full bound a aK n1 m1
        else some (aK, n1, m1)
      pure (.app f' a', n2, m2)
    | _ => none
  | .letE _ _ ty v b =>
    match eK with
    | .letE tyK vK bK lm => do
      let (ty', n1, m1) ←
        if needsBinderUnder full bound ty then
          applyRawRootStep ps blocks sharing full bound ty tyK nodes memo
        else some (tyK, nodes, memo)
      let (v', n2, m2) ←
        if needsBinderUnder full bound v then
          applyRawRootStep ps blocks sharing full bound v vK n1 m1
        else some (vK, n1, m1)
      let (b', n3, m3) ←
        if needsBinderUnder full bound b then
          applyRawRootStep ps blocks sharing full bound b bK n2 m2
        else some (bK, n2, m2)
      pure (.letE ty' v' b' lm, n3, m3)
    | _ => none
  | .prj _ _ inner =>
    match eK with
    | .proj s i innerK => do
      let (inner', n1, m1) ← applyRawRootStep ps blocks sharing full bound inner innerK nodes memo
      pure (.proj s i inner', n1, m1)
    | _ => none
  | .share idx =>
    if _h : idx.toNat < bound then
      match nodes with
      | .share variant :: rest =>
        match memo[(idx.toNat, variant.toNat)]? with
        | some cached => some (cached, rest, memo)
        | none => do
          let entry ← sharing[idx.toNat]?
          let entryNodes ← blocks[(true, idx.toNat, variant.toNat)]?
          let (res, afterEntry, m1) ←
            applyRawRootStep ps blocks sharing full idx.toNat entry eK entryNodes memo
          match afterEntry with
          | [] => pure (res, rest, m1.insert (idx.toNat, variant.toNat) res)
          | _ => none
      | _ => none
    else none
  | _ => none
termination_by (bound, sizeOf ix)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- DAG-preserving alignment of a single root expression `eK` against its source `Ixon.Expr` `ix`:
applies the record's binder section in `O(DAG)` via `applyRawRootStep`, then runs memoized
`zetaReduceFast` (provably equal to `zetaReduce`). -/
def alignRootFast (ps : List LevelParam) (rctx : RecordCtx) (root : Nat)
    (ix : _root_.Ixon.Expr) (eK : Expr .anon) : Option (Expr .anon) := do
  let bound := rctx.sharing.size
  let raw ←
    if needsBinderUnder rctx.full bound ix then
      let nodes ← rctx.blocks[(false, root, 0)]?
      let (res, remaining, _) ←
        applyRawRootStep ps rctx.blocks rctx.sharing rctx.full bound ix eK nodes {}
      match remaining with
      | [] => pure res
      | _ => none
    else pure eK
  pure (zetaReduceFast raw)

/-- Record location of a constant, carrying its precomputed `RecordCtx` so binder alignment runs
in `O(DAG)` on demand only for installed non-pinned, non-silent constants. -/
inductive ConstLoc where
  | defn (rctx : RecordCtx) (base : Nat) (d : _root_.Ixon.Definition)
  | axio (rctx : RecordCtx) (ax : _root_.Ixon.Axiom)
  | quot (rctx : RecordCtx) (q : _root_.Ixon.Quotient)
  | ind (rctx : RecordCtx) (block : _root_.Address) (idx base : Nat)
      (ind : _root_.Ixon.Inductive)
  | ctor (rctx : RecordCtx) (base : Nat) (ct : _root_.Ixon.Constructor)
  | recr (rctx : RecordCtx) (base : Nat) (rc : _root_.Ixon.Recursor)

/-- Build a map from reader keys to their source record locations over `records`. -/
def buildLocMap (cx : Reader.Ctx .anon) (records : List (_root_.Address × _root_.Ixon.Constant)) :
    Std.HashMap (Key .anon) ConstLoc :=
  records.foldl (init := {}) fun m (owner, c) =>
    match c.info with
    | .defn d =>
      match cx.memberKey (.member owner 0) with
      | .ok k => if m.contains k then m else m.insert k (.defn (RecordCtx.ofConstant c) 0 d)
      | .error _ => m
    | .axio ax =>
      match cx.memberKey (.member owner 0) with
      | .ok k => if m.contains k then m else m.insert k (.axio (RecordCtx.ofConstant c) ax)
      | .error _ => m
    | .quot q =>
      match cx.memberKey (.member owner 0) with
      | .ok k => if m.contains k then m else m.insert k (.quot (RecordCtx.ofConstant c) q)
      | .error _ => m
    | .recr rc =>
      match cx.memberKey (.member owner 0) with
      | .ok k => if m.contains k then m else m.insert k (.recr (RecordCtx.ofConstant c) 0 rc)
      | .error _ => m
    | .muts ms =>
      let rctx := RecordCtx.ofConstant c
      let (m', _) := ms.toList.zipIdx.foldl (init := (m, 0)) fun (acc, base) (mc, i) =>
        let acc' := match mc with
          | .defn d =>
            match cx.memberKey (.member owner i) with
            | .ok k => if acc.contains k then acc else acc.insert k (.defn rctx base d)
            | .error _ => acc
          | .indc ind =>
            let acc1 := match cx.memberKey (.member owner i) with
              | .ok k => if acc.contains k then acc else acc.insert k (.ind rctx owner i base ind)
              | .error _ => acc
            ind.ctors.toList.zipIdx.foldl (init := acc1) fun a2 (ct, j) =>
              match cx.memberKey (.ctor owner i j) with
              | .ok k => if a2.contains k then a2 else a2.insert k (.ctor rctx (base + 1 + j) ct)
              | .error _ => a2
          | .recr rc =>
            match cx.memberKey (.member owner i) with
            | .ok k => if acc.contains k then acc else acc.insert k (.recr rctx base rc)
            | .error _ => acc
        (acc', base + mutConstRoots mc)
      m'
    | _ => m

/-- Decided literal-aware resolution check for one constant, using the verified DAG-memoized
`Ix.Kernel.Cached.constsResolveFC` walk over `fe`. -/
def constResolvesAlignedF (fe : FEnv .anon) (c : ConstantInfo .anon) : Bool :=
  Ix.Kernel.Cached.constsResolveFC fe c.toConstantVal.type &&
    match c with
    | .defnInfo _ v _ => Ix.Kernel.Cached.constsResolveFC fe v
    | .recInfo _ _ _ rules => rules.all fun r => Ix.Kernel.Cached.constsResolveFC fe r.rhs
    | .projInfo tbl =>
      (fe.find? tbl.ctor).isSome &&
        tbl.bodies.size == tbl.numFields &&
        tbl.bodies.all fun b => Ix.Kernel.Cached.constsResolveFC fe b
    | _ => true

/-- Decided literal-aware `ReadClosed` check over `env` (`O(|env|)` via `mkFEnv`). -/
def readClosedAlignedB (env : Env .anon) : Bool :=
  let fe := mkFEnv env
  (fe.find? natZeroName).isSome &&
  (fe.find? natSuccName).isSome &&
  (fe.find? falseName).isSome &&
  (fe.find? eqName).isSome &&
  (fe.find? boolTrueName).isSome &&
  (fe.find? boolFalseName).isSome &&
  env.consts.all (constResolvesAlignedF fe)

/-- `readClosedAlignedB` implies `ReadClosed`. -/
theorem readClosed_of_alignedB {env : Env .anon} (h : readClosedAlignedB env = true) :
    ReadClosed env := by
  unfold readClosedAlignedB at h
  simp only [Bool.and_eq_true, mkFEnv_find?, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hZ, hS⟩, hF⟩, hE⟩, hBT⟩, hBF⟩, hall⟩ := h
  have hCR : ∀ c ∈ env.consts,
      c.toConstantVal.type.constsResolve env = true ∧
      (∀ cv v hint, c = .defnInfo cv v hint → v.constsResolve env = true) ∧
      (∀ cv mI rP rules, c = .recInfo cv mI rP rules → ∀ rl ∈ rules, rl.rhs.constsResolve env = true) ∧
      (∀ tbl, c = .projInfo tbl → (env.find? tbl.ctor).isSome = true ∧
        tbl.bodies.size = tbl.numFields ∧ ∀ b ∈ tbl.bodies, b.constsResolve env = true) := by
    intro c hc
    have h1 := hall c hc
    unfold constResolvesAlignedF at h1
    rw [Bool.and_eq_true, Ix.Kernel.Cached.constsResolveFC_spec, constsResolveF_eq] at h1
    refine ⟨h1.1, ?_, ?_, ?_⟩
    · intro cv v hint heq
      subst heq
      simpa [Ix.Kernel.Cached.constsResolveFC_spec, constsResolveF_eq] using h1.2
    · intro cv mI rP rules heq rl hrl
      subst heq
      have hr := List.all_eq_true.mp h1.2 rl hrl
      simpa [Ix.Kernel.Cached.constsResolveFC_spec, constsResolveF_eq] using hr
    · intro tbl heq
      subst heq
      simp only [Bool.and_eq_true, mkFEnv_find?, beq_iff_eq] at h1
      refine ⟨h1.2.1.1, h1.2.1.2, fun b hb => ?_⟩
      have hb' := Array.all_eq_true_iff_forall_mem.mp h1.2.2 b hb
      simpa [Ix.Kernel.Cached.constsResolveFC_spec, constsResolveF_eq] using hb'
  refine ⟨⟨IxCC.Correct.Closure.heldIn_of_find hZ, IxCC.Correct.Closure.heldIn_of_find hS⟩,
    fun c hc => IxCC.Correct.Closure.refsInL_of_constsResolve (hCR c hc).1,
    fun cv v hint hc => IxCC.Correct.Closure.refsInL_of_constsResolve ((hCR _ hc).2.1 cv v hint rfl),
    fun cv mI rP rules hc rl hrl =>
      IxCC.Correct.Closure.refsInL_of_constsResolve ((hCR _ hc).2.2.1 cv mI rP rules rfl rl hrl),
    IxCC.Correct.Closure.heldIn_of_find hF,
    IxCC.Correct.Closure.heldIn_of_find hE,
    ⟨IxCC.Correct.Closure.heldIn_of_find hBT, IxCC.Correct.Closure.heldIn_of_find hBF⟩,
    ?_, ?_⟩
  · intro T i entry hproj _
    obtain ⟨tbl, hfind, _, rfl⟩ := Env.findProj?_some hproj
    have hm := List.mem_of_find?_eq_some hfind
    exact IxCC.Correct.Closure.heldIn_of_find ((hCR _ hm).2.2.2 tbl rfl).1
  · intro T i entry hproj _
    obtain ⟨tbl, hfind, hi, rfl⟩ := Env.findProj?_some hproj
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨-, hsz, hbodies⟩ := (hCR _ hm).2.2.2 tbl rfl
    simp only [ProjTable.entry_body]
    have hi' : i < tbl.bodies.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
    exact IxCC.Correct.Closure.refsInL_of_constsResolve (hbodies _ (Array.getElem_mem hi'))

/-- Push a fresh constant onto an `FEnv`, failing if its name is already present. -/
def pushAlignedFresh (fe : FEnv .anon) (ci : ConstantInfo .anon) : Except String (FEnv .anon) :=
  if (fe.find? ci.name).isSome then
    .error s!"duplicate constant {ci.name}"
  else
    .ok (fe.push ci)

/-- Push a list of fresh constants in order onto an `FEnv`. -/
def pushAlignedList (fe : FEnv .anon) : List (ConstantInfo .anon) → Except String (FEnv .anon)
  | [] => .ok fe
  | ci :: rest => do
    let fe' ← pushAlignedFresh fe ci
    pushAlignedList fe' rest

/-- Split an inductive block into its formers, constructors, and recursors. -/
def splitBlockMembers : List (ConstantInfo .anon) →
    Option (List (ConstantVal .anon) × List (ConstantVal .anon × Nat × Nat) ×
      List (ConstantVal .anon × Nat × Nat × List (RecRule .anon)))
  | [] => some ([], [], [])
  | ci :: rest => do
    let (inds, ctors, recs) ← splitBlockMembers rest
    match ci with
    | .indInfo cv _ => pure (cv :: inds, ctors, recs)
    | .ctorInfo cv nP nF => pure (inds, (cv, nP, nF) :: ctors, recs)
    | .recInfo cv mI rP rules => pure (inds, ctors, (cv, mI, rP, rules) :: recs)
    | _ => none

/-- Check whether an inductive block is native (at most one former, non-nested constructors,
and at most one non-nested recursor; or twin recursors for an already-installed block). -/
def isNativeBlock (nP : Nat) (inds : List (ConstantVal .anon))
    (ctors : List (ConstantVal .anon × Nat × Nat))
    (recs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))) : Bool :=
  match inds, recs with
  | [], _ :: _ => true
  | [cvT], [] =>
    !reservedBasisNames.contains cvT.name &&
    ctors.all (fun c => c.2.1 == nP && c.1.levelParams == cvT.levelParams &&
      !reservedBasisNames.contains c.1.name) &&
    match cvT.type.piBinders with
    | (bs, .sort _) =>
      decide (nP ≤ bs.length) &&
      let nIdx := bs.length - nP
      ctors.all fun (cvC, _, nF) =>
        match recCtorKinds cvT.name cvT.levelParams nP nIdx (cvC, nF) with
        | some ks => ks.all fun k => k != .negative && k != .unsupported
        | none => false
    | _ => false
  | [cvT], [(cvR, mI, rP, rules)] =>
    !reservedBasisNames.contains cvT.name &&
    !reservedBasisNames.contains cvR.name &&
    ctors.all (fun c => c.2.1 == nP && c.1.levelParams == cvT.levelParams &&
      !reservedBasisNames.contains c.1.name) &&
    rP == nP + 1 + ctors.length &&
    rules.length == ctors.length &&
    match nativeCounts? nP cvT ctors mI rP with
    | some (_, nIdx) =>
      mI == rP + nIdx &&
      ctors.all fun (cvC, _, nF) =>
        match recCtorKinds cvT.name cvT.levelParams nP nIdx (cvC, nF) with
        | some ks => ks.all fun k => k != .negative && k != .unsupported
        | none => false
    | none => false
  | _, _ => false

/-- Align a recursor's rules directly from its `RecordCtx` using `alignRootFast` and `sumRules`
bits (`recRulePlain`, `paramsBlind := true`, `recRuleBits`), in `O(DAG)`. -/
def alignRecRulesFast (find? : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (lps : List LevelParam) (mI rP : Nat) (recTy : Expr .anon)
    (rctx : RecordCtx) (base : Nat) (ixRules : List _root_.Ixon.RecursorRule) :
    Nat → List (RecRule .anon) → Option (List (RecRule .anon))
  | _, [] => if ixRules.isEmpty then some [] else none
  | j, rl :: rls =>
    match ixRules with
    | [] => none
    | ru :: rus =>
      match alignRootFast lps rctx (base + 1 + j) ru.rhs rl.rhs, find? rl.ctor with
      | some rhs', some (.ctorInfo cvC nP _) =>
        let rl' := recRuleBits find? recName
          { ctor := rl.ctor, nfields := rl.nfields, ctorParams := nP,
            fire := if Expr.recRulePlain recTy mI rP nP cvC.levelParams then .plain else .inert,
            rhs := rhs', paramsBlind := true }
        match alignRecRulesFast find? recName lps mI rP recTy rctx base rus (j + 1) rls with
        | some rest => some (rl' :: rest)
        | none => none
      | _, _ => none

/-- Install one declaration into `fe` in aligned form (pure, no type checking, `O(DAG)`). When
`allowModeled = false` (the default for `readAligned`), mutual and nested inductive blocks are
refused; when `allowModeled = true`, their declared members are aligned without model-family
auxiliaries. -/
def installAlignedDecl (t : RoleTable) (locs : Std.HashMap (Key .anon) ConstLoc)
    (allowModeled : Bool) (fe : FEnv .anon) (d : Declaration .anon) : Except String (FEnv .anon) := do
  let locOf (k : Key .anon) : Except String ConstLoc :=
    match locs[k]? with
    | none => .error s!"no record location for {k}"
    | some loc => .ok loc
  match d with
  | .basisDecl kind =>
    pushAlignedList fe kind.declsA
  | .quotDecl k cv =>
    unless quotPinHit k cv do
      throw s!"quotient declaration {cv.name} does not match pin"
    match k with
    | .type => pushAlignedList fe BasisKind.quotK.declsA
    | _ => .ok fe
  | .axiomDecl cv =>
    if cv.name == quotSoundName || IxVM.Consistency.inertKey cv.name then
      .ok fe
    else if cv.name == propextName || cv.name == choiceName then
      match ← locOf cv.name with
      | .axio rctx ax =>
        match alignRootFast cv.levelParams rctx 0 ax.typ cv.type with
        | some ty' => pushAlignedFresh fe (.axiomInfo ⟨cv.name, cv.levelParams, ty'⟩)
        | none => .error s!"alignRootFast failed on axiom {cv.name}"
      | .defn rctx base d =>
        match alignRootFast cv.levelParams rctx base d.typ cv.type with
        | some ty' => pushAlignedFresh fe (.axiomInfo ⟨cv.name, cv.levelParams, ty'⟩)
        | none => .error s!"alignRootFast failed on axiom {cv.name}"
      | _ => .error s!"unexpected record kind for axiom {cv.name}"
    else
      .error s!"non-standard axiom {cv.name}"
  | .opaqueDecl cv _ =>
    if cv.name.isCompilerTrustOpaque then
      .ok fe
    else
      match ← locOf cv.name with
      | .defn rctx base d =>
        match alignRootFast cv.levelParams rctx base d.typ cv.type with
        | some ty' => pushAlignedFresh fe (.axiomInfo ⟨cv.name, cv.levelParams, ty'⟩)
        | none => .error s!"alignRootFast failed on opaque {cv.name}"
      | _ => .error s!"unexpected record kind for opaque {cv.name}"
  | .defnDecl cv val hint =>
    match ← locOf cv.name with
    | .defn rctx base d =>
      match alignRootFast cv.levelParams rctx base d.typ cv.type,
            alignRootFast cv.levelParams rctx (base + 1) d.value val with
      | some ty', some val' =>
        pushAlignedFresh fe (.defnInfo ⟨cv.name, cv.levelParams, ty'⟩ val' hint)
      | _, _ => .error s!"alignRootFast failed on defn {cv.name}"
    | _ => .error s!"unexpected record kind for defn {cv.name}"
  | .thmDecl cv val =>
    match ← locOf cv.name with
    | .defn rctx base d =>
      match alignRootFast cv.levelParams rctx base d.typ cv.type,
            alignRootFast cv.levelParams rctx (base + 1) d.value val with
      | some ty', some val' =>
        pushAlignedFresh fe (.thmInfo ⟨cv.name, cv.levelParams, ty'⟩ val')
      | _, _ => .error s!"alignRootFast failed on thm {cv.name}"
    | _ => .error s!"unexpected record kind for thm {cv.name}"
  | .indDecl block nP =>
    match basisPinHit block with
    | some kind => pushAlignedList fe kind.declsA
    | none =>
      let some (inds, ctors, recs) := splitBlockMembers block
        | throw "indDecl contains non-inductive constant"
      let native := isNativeBlock nP inds ctors recs
      unless native || allowModeled do
        throw "modeled block (mutual or nested inductive)"
      -- 1. Align all constructors first (they depend only on their own binder sections).
      let mut ctorsA : List (ConstantVal .anon × Nat × Nat) := []
      for (cvC, nPc, nF) in ctors do
        match ← locOf cvC.name with
        | .ctor rctx base ct =>
          match alignRootFast cvC.levelParams rctx base ct.typ cvC.type with
          | some ty' => ctorsA := ctorsA ++ [(⟨cvC.name, cvC.levelParams, ty'⟩, nPc, nF)]
          | none => throw s!"alignRootFast failed on ctor {cvC.name}"
        | _ => throw s!"unexpected record kind for ctor {cvC.name}"
      -- 2. Lookup helper over aligned constructors (no `FEnv` copy, preserving `fe` linearity).
      let findCtor : Key .anon → Option (ConstantInfo .anon) := fun k =>
        match ctorsA.find? (fun c => c.1.name == k) with
        | some (cvC, nPc, nF) => some (.ctorInfo cvC nPc nF)
        | none => fe.find? k
      -- 3. Align all type formers and push formers + constructors into `fe`.
      let mut indsA : List (ConstantInfo .anon) := []
      for cvT in inds do
        let ciT ←
          match ← locOf cvT.name with
          | .ind rctx blockAddr idx base indv =>
            match alignRootFast cvT.levelParams rctx base indv.typ cvT.type with
            | some ty' =>
              let cvT' : ConstantVal .anon := ⟨cvT.name, cvT.levelParams, ty'⟩
              if native then
                let singleCtor? :=
                  if indv.ctors.size == 1 then
                    indv.ctors[0]?.map fun ct =>
                      (IxVM.Consistency.ctorAddr blockAddr idx 0, ct.fields.toNat)
                  else none
                let imeta : IndMeta := ⟨indv.params.toNat, indv.indices.toNat, singleCtor?⟩
                pure (ConstantInfo.indInfo cvT' (alignIndCaps t imeta findCtor cvT'))
              else
                pure (ConstantInfo.indInfo cvT' {})
            | none => throw s!"alignRootFast failed on ind {cvT.name}"
          | _ => throw s!"unexpected record kind for ind {cvT.name}"
        indsA := indsA ++ [ciT]
      let mut fe' ← pushAlignedList fe indsA
      fe' ← pushAlignedList fe' (ctorsA.map fun (cvC, nPc, nF) => .ctorInfo cvC nPc nF)
      -- 4. Align all recursors using `fe'` (which now holds the formers and constructors).
      for (cvR, mI, rP, rules) in recs do
        match ← locOf cvR.name with
        | .recr rctx base rc =>
          let some ty' := alignRootFast cvR.levelParams rctx base rc.typ cvR.type
            | throw s!"alignRootFast failed on rec {cvR.name}"
          let some rules' :=
            alignRecRulesFast fe'.find? cvR.name cvR.levelParams mI rP ty' rctx base
              rc.rules.toList 0 rules
            | throw s!"alignRecRulesFast failed on rec {cvR.name}"
          fe' ← pushAlignedFresh fe' (.recInfo ⟨cvR.name, cvR.levelParams, ty'⟩ mI rP rules')
        | _ => throw s!"unexpected record kind for rec {cvR.name}"
      -- 5. For a native single-constructor index-free structure, install its aligned projection table.
      if native then
        match indsA, ctorsA with
        | [.indInfo cvT' _], [(cvC', nPc, nF)] =>
          if !reservedBasisNames.contains cvT'.name then
            match alignedTableOf cvT' cvC' nPc nF with
            | some tbl => fe' ← pushAlignedFresh fe' (.projInfo tbl)
            | none => pure ()
        | _, _ => pure ()
      pure fe'

/-- Install all declarations in aligned form and enforce decided literal-aware closure
(`readClosedAlignedB`). -/
def installAlignedDecls (t : RoleTable) (locs : Std.HashMap (Key .anon) ConstLoc)
    (allowModeled : Bool) (ds : Array (Declaration .anon)) : Except String (Env .anon) := do
  let fe ← ds.foldlM (installAlignedDecl t locs allowModeled) (mkFEnv Env.empty)
  let env := fe.env
  unless readClosedAlignedB env do
    throw "aligned reading failed closure check (ReadClosed)"
  pure env

/-- Core of `readAligned` (parametric in `allowModeled`): byte admission, role table, prelude,
canonical decoding, bare stream reader over logical records, pure aligned install, and decided
closure check. -/
def readAlignedCore (allowModeled : Bool)
    (prelude : RoleTable → Except String (Reader.Prelude .anon))
    (hash : ByteArray → _root_.Address) (binding : Admission.Binding)
    (limits : Admission.Limits) (records : Admission.Records) (blobs : Ingress.Blobs)
    (hint : ConstRef _root_.Address → Option ReducibilityHint) :
    Except Admission.TierError (Env .anon) := do
  (Admission.preflight limits records blobs).mapError (.entry ∘ Admission.Error.ofBytes)
  (Admission.uniqueKeys records blobs).mapError (.entry ∘ Admission.Error.ofBytes)
  (Admission.authenticate hash records blobs).mapError (.entry ∘ Admission.Error.ofBytes)
  let t ← (Admission.admitBinding hash binding).mapError (.entry ∘ .binding)
  let pre ← (prelude t).mapError (.entry ∘ .prelude)
  let constants ← (Admission.decodeWithin limits records).mapError
    (.entry ∘ Admission.Error.ofBytes)
  let logical := (Admission.partitionTier constants).1
  let (_, decls) ← (Admission.readStreamBare hash t pre logical blobs hint).mapError .entry
  let cx := Admission.streamContext hash t pre logical blobs hint
  let locs := buildLocMap cx (logical ++ pre.records.toList)
  let prepared := Frontend.preparePrelude pre.ix decls
  (installAlignedDecls t locs allowModeled prepared).mapError fun msg =>
    .entry (.kernel (.notImplemented [MsgPart.text msg]) 0)

/-- Read prepared inputs in aligned form (`allowModeled = false` for strict native-only scope). -/
def readAlignedPrepared (allowModeled : Bool) (env : IxCC.Ixon.V3.Env)
    (limits : Admission.Limits) (p : IxCC.Src.KernelFront.Prepared) :
    Except IxCC.Src.KernelFront.Refusal EnvReading := do
  let blobs := IxCC.Src.KernelFront.blobsOf env
  let constants ← (Admission.decodeWithin limits p.records).mapError
    fun e => IxCC.Src.KernelFront.Refusal.ofError (Admission.Error.ofBytes e)
  let hints := IxCC.Src.KernelFront.HintTable.of env.hints constants
  let kenv ← (readAlignedCore allowModeled (IxCC.Src.KernelFront.preludeSource p.pre)
    IxCC.Src.KernelFront.hash p.binding limits p.records blobs hints.lookup).mapError
    (IxCC.Src.KernelFront.Refusal.ofTierError p.records)
  pure { kenv,
         keyAt := fun a => ((Admission.streamContext IxCC.Src.KernelFront.hash p.table p.pre
           constants blobs hints.lookup).keyAt (IxCC.Src.KernelFront.kaddr a)).toOption }

/-- **The aligned reading (native-only scope)**: keys identical to `readEnv`, terms aligned from
`c.binders` with lets ζ-reduced, declared constructors/recursors/alias formers, `sumRules` bits,
`nativeCapsAt`, `alignedTableOf`, and decided literal-aware closure. -/
def readAligned (env : IxCC.Ixon.V3.Env) (limits : Admission.Limits) :
    Except IxCC.Src.KernelFront.Refusal EnvReading := do
  let p ← IxCC.Src.KernelFront.prepare env limits
  readAlignedPrepared false env limits p

/-- **The aligned reading including declared mutual/nested blocks** (for corpus measurements
across all closures, without generating model-family auxiliaries). -/
def readAlignedWithModeled (env : IxCC.Ixon.V3.Env) (limits : Admission.Limits) :
    Except IxCC.Src.KernelFront.Refusal EnvReading := do
  let p ← IxCC.Src.KernelFront.prepare env limits
  readAlignedPrepared true env limits p

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok v => exact congrArg Except.ok (Except.ok.inj h)

/-- **`readAligned` satisfies `ReadClosed` unconditionally by construction.** -/
theorem readAlignedCore_closed {allowModeled : Bool}
    {prelude : RoleTable → Except String (Reader.Prelude .anon)}
    {hash : ByteArray → _root_.Address} {binding : Admission.Binding}
    {limits : Admission.Limits} {records : Admission.Records} {blobs : Ingress.Blobs}
    {hint : ConstRef _root_.Address → Option ReducibilityHint} {kenv : Env .anon}
    (h : readAlignedCore allowModeled prelude hash binding limits records blobs hint = .ok kenv) :
    ReadClosed kenv := by
  unfold readAlignedCore at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  have hi := except_mapError_ok h
  unfold installAlignedDecls at hi
  obtain ⟨fe, -, hchk⟩ := except_bind_ok hi
  dsimp only at hchk
  split at hchk
  · rename_i hcl
    simp only [pure, Except.pure, Except.ok.injEq] at hchk
    subst hchk
    exact readClosed_of_alignedB hcl
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hchk

/-- **`ReadClosed` holds of every reading `readAligned` returns.** -/
theorem readAligned_closed {env : IxCC.Ixon.V3.Env} {limits : Admission.Limits}
    {r : EnvReading} (h : readAligned env limits = .ok r) : ReadClosed r.kenv := by
  unfold readAligned at h
  obtain ⟨p, -, hp⟩ := except_bind_ok h
  unfold readAlignedPrepared at hp
  obtain ⟨_, -, hp⟩ := except_bind_ok hp
  obtain ⟨kenv, hk, hr⟩ := except_bind_ok hp
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  exact readAlignedCore_closed (except_mapError_ok hk)

/-- **`ReadClosed` holds of every reading `readAlignedWithModeled` returns.** -/
theorem readAlignedWithModeled_closed {env : IxCC.Ixon.V3.Env} {limits : Admission.Limits}
    {r : EnvReading} (h : readAlignedWithModeled env limits = .ok r) : ReadClosed r.kenv := by
  unfold readAlignedWithModeled at h
  obtain ⟨p, -, hp⟩ := except_bind_ok h
  unfold readAlignedPrepared at hp
  obtain ⟨_, -, hp⟩ := except_bind_ok hp
  obtain ⟨kenv, hk, hr⟩ := except_bind_ok hp
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  exact readAlignedCore_closed (except_mapError_ok hk)

/-! ## Compatible model restriction (`ConstCompat`, `hasModel_of_compat`)

`ReadsIn.functional` determines definitions up to their reducibility hint (`SameReading`), and
`alignedTableOf` uses conservative projection guard levels `.succ .zero` (never zero) without
type inference. Neither difference weakens any `Denotes` rule, and both transport `Model V big`
to `Model V small` directly. -/

/-- Two stored constants agree on every field `Model` reads: literally equal, the same definition
up to its reducibility hint, or the same projection table up to guard strengthening. -/
def ConstCompat (big small : ConstantInfo .anon) : Prop :=
  small = big ∨
  (∃ cv v h_b h_s, big = .defnInfo cv v h_b ∧ small = .defnInfo cv v h_s) ∨
  (∃ tbl_b tbl_s, big = .projInfo tbl_b ∧ small = .projInfo tbl_s ∧
    tbl_s.structName = tbl_b.structName ∧
    tbl_s.levelParams = tbl_b.levelParams ∧
    tbl_s.numParams = tbl_b.numParams ∧
    tbl_s.ctor = tbl_b.ctor ∧
    tbl_s.numFields = tbl_b.numFields ∧
    tbl_s.bodies = tbl_b.bodies ∧
    tbl_s.structSort = tbl_b.structSort ∧
    tbl_s.off = tbl_b.off ∧
    ∀ i, i < tbl_s.numFields → ∀ φ,
      Level.eval φ tbl_s.structSort = 0 →
      Level.eval φ (tbl_s.guards.getD i .zero) = 0 →
      Level.eval φ (tbl_b.guards.getD i .zero) = 0)

theorem ConstCompat.toConstantVal_eq {big small : ConstantInfo .anon}
    (h : ConstCompat big small) : small.toConstantVal = big.toConstantVal := by
  rcases h with rfl | ⟨cv, v, hb, hs, rfl, rfl⟩ | ⟨tb, ts, rfl, rfl, hsn, hlps, -⟩
  · rfl
  · rfl
  · simp [ConstantInfo.toConstantVal, hsn, hlps]

theorem ConstCompat.name_eq {big small : ConstantInfo .anon} (h : ConstCompat big small) :
    small.name = big.name :=
  congrArg ConstantVal.name h.toConstantVal_eq

/-- Compatible projection-table lookup: same presence, and when present, equal fields except
`fieldSort` which is at least as strong in `small`. -/
def ProjCompat (big small : Env .anon) (T : Key .anon) (i : Nat) : Prop :=
  (small.findProj? T i = none ∧ big.findProj? T i = none) ∨
  ∃ e_b e_s, big.findProj? T i = some e_b ∧ small.findProj? T i = some e_s ∧
    e_s.structName = e_b.structName ∧
    e_s.idx = e_b.idx ∧
    e_s.levelParams = e_b.levelParams ∧
    e_s.numParams = e_b.numParams ∧
    e_s.ctor = e_b.ctor ∧
    e_s.numFields = e_b.numFields ∧
    e_s.body = e_b.body ∧
    e_s.structSort = e_b.structSort ∧
    e_s.off = e_b.off ∧
    ∀ φ, Level.eval φ e_s.structSort = 0 →
      Level.eval φ e_s.fieldSort = 0 →
      Level.eval φ e_b.fieldSort = 0

/-- Constant lookup agreement up to `ConstCompat`. -/
def FindCompat (big small : Env .anon) (n : Key .anon) : Prop :=
  ∀ c_s, small.find? n = some c_s → ∃ c_b, big.find? n = some c_b ∧ ConstCompat c_b c_s

/-- From `FindCompat` and `ConstCompat`, lookups at every key of `small` agree on `ConstCompat`. -/
theorem findCompat_of_sub {big small : Env .anon} (hnd : (big.consts.map (·.name)).Nodup)
    (hsub : ∀ c ∈ small.consts, ∃ c' ∈ big.consts, ConstCompat c' c) :
    ∀ n, FindCompat big small n := by
  intro n c_s hs
  have hm_s := List.mem_of_find?_eq_some hs
  have hn_s : c_s.name = n := by simpa using List.find?_some hs
  obtain ⟨c_b, hm_b, hcomp⟩ := hsub c_s hm_s
  have hn_b : c_b.name = n := hcomp.name_eq.symm.trans hn_s
  cases hb : big.find? n with
  | none =>
    unfold Env.find? at hb
    have := List.find?_eq_none.mp hb c_b hm_b
    simp [hn_b] at this
  | some c_b' =>
    have hm_b' := List.mem_of_find?_eq_some hb
    have hn_b' : c_b'.name = n := by simpa using List.find?_some hb
    have heq := IxVM.Consistency.eq_of_name_eq hnd hm_b' hm_b (hn_b'.trans hn_b.symm)
    subst heq
    exact ⟨c_b', rfl, hcomp⟩

section CompatModel

variable {V : Type u} [SetTheory V]

private theorem projVal_eq_of_off {cval : Key .anon → (LevelParam → Nat) → V}
    {T : Key .anon} {i : Nat} {e₁ e₂ : ProjEntry .anon} (hoff : e₁.off = e₂.off) (P : V) :
    projVal cval T i e₁ P = projVal cval T i e₂ P := by
  unfold projVal
  rw [hoff]

/-- Denotation transports forward from `big` to `small` under `FindCompat` and `ProjCompat`. -/
theorem denotes_compat_fwd {cval : Key .anon → (LevelParam → Nat) → V} {big small : Env .anon}
    {φ : LevelParam → Nat} {K : Key .anon → Prop}
    (hfind : ∀ n, K n → ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧
      ConstCompat c_b c_s)
    (hproj : ∀ T i, K T → ProjCompat big small T i)
    (hnat : NatKeys K) :
    ∀ {ρ : BVarIdx → V} {e : Expr .anon} {v : V},
      Denotes cval big φ ρ e v → RefsInL K e → Denotes cval small φ ρ e v := by
  intro ρ e v h
  induction h with
  | bvar => exact fun _ => .bvar
  | sort => exact fun _ => .sort
  | const hf hlen =>
    intro hK
    obtain ⟨c_b, c_s, hfb, hfs, hcomp⟩ := hfind _ hK
    rw [hf] at hfb
    cases hfb
    rw [← hcomp.toConstantVal_eq] at hlen ⊢
    exact .const hfs hlen
  | app _ _ ihf iha =>
    intro hK
    exact .app (ihf hK.1) (iha hK.2)
  | lam _ _ hP ihA ihF =>
    intro hK
    exact .lam (ihA hK.1) (fun x hx => ihF x hx hK.2) hP
  | pi _ _ hP ihA ihB =>
    intro hK
    exact .pi (ihA hK.1) (fun x hx => ihB x hx hK.2) hP
  | proj_table ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨_, hbn⟩ | ⟨eb, es, hfb, hfs, -, -, -, -, -, -, -, -, hoff, -⟩
    · rw [ht] at hbn; cases hbn
    · rw [ht] at hfb; cases hfb
      rw [← projVal_eq_of_off hoff]
      exact .proj_table hfs (ih hK.2)
  | proj_fst ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨hsn, _⟩ | ⟨eb, _, hfb, _⟩
    · exact .proj_fst hsn (ih hK.2)
    · rw [ht] at hfb; cases hfb
  | proj_snd ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨hsn, _⟩ | ⟨eb, _, hfb, _⟩
    · exact .proj_snd hsn (ih hK.2)
    · rw [ht] at hfb; cases hfb
  | natLit _ ih => exact fun _ => .natLit (ih (IxCC.Correct.Lit.refsInL_natLit hnat _))
  | strLit _ ih => exact fun hK => .strLit (ih (IxCC.Correct.Lit.refsInL_strLit hK _))

/-- Denotation transports backward from `small` to `big` under `FindCompat` and `ProjCompat`. -/
theorem denotes_compat_bwd {cval : Key .anon → (LevelParam → Nat) → V} {big small : Env .anon}
    {φ : LevelParam → Nat} {K : Key .anon → Prop}
    (hfind : ∀ n, K n → ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧
      ConstCompat c_b c_s)
    (hproj : ∀ T i, K T → ProjCompat big small T i)
    (hnat : NatKeys K) :
    ∀ {ρ : BVarIdx → V} {e : Expr .anon} {v : V},
      Denotes cval small φ ρ e v → RefsInL K e → Denotes cval big φ ρ e v := by
  intro ρ e v h
  induction h with
  | bvar => exact fun _ => .bvar
  | sort => exact fun _ => .sort
  | const hf hlen =>
    intro hK
    obtain ⟨c_b, c_s, hfb, hfs, hcomp⟩ := hfind _ hK
    rw [hf] at hfs
    cases hfs
    rw [hcomp.toConstantVal_eq] at hlen ⊢
    exact .const hfb hlen
  | app _ _ ihf iha =>
    intro hK
    exact .app (ihf hK.1) (iha hK.2)
  | lam _ _ hP ihA ihF =>
    intro hK
    exact .lam (ihA hK.1) (fun x hx => ihF x hx hK.2) hP
  | pi _ _ hP ihA ihB =>
    intro hK
    exact .pi (ihA hK.1) (fun x hx => ihB x hx hK.2) hP
  | proj_table ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨hsn, _⟩ | ⟨eb, es, hfb, hfs, -, -, -, -, -, -, -, -, hoff, -⟩
    · rw [ht] at hsn; cases hsn
    · rw [ht] at hfs; cases hfs
      rw [projVal_eq_of_off hoff]
      exact .proj_table hfb (ih hK.2)
  | proj_fst ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨_, hbn⟩ | ⟨_, es, _, hfs, _⟩
    · exact .proj_fst hbn (ih hK.2)
    · rw [ht] at hfs; cases hfs
  | proj_snd ht _ ih =>
    intro hK
    rcases hproj _ _ hK.1 with ⟨_, hbn⟩ | ⟨_, es, _, hfs, _⟩
    · exact .proj_snd hbn (ih hK.2)
    · rw [ht] at hfs; cases hfs
  | natLit _ ih => exact fun _ => .natLit (ih (IxCC.Correct.Lit.refsInL_natLit hnat _))
  | strLit _ ih => exact fun hK => .strLit (ih (IxCC.Correct.Lit.refsInL_strLit hK _))

theorem denotesList_compat_bwd {cval : Key .anon → (LevelParam → Nat) → V} {big small : Env .anon}
    {φ : LevelParam → Nat} {K : Key .anon → Prop}
    (hfind : ∀ n, K n → ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧
      ConstCompat c_b c_s)
    (hproj : ∀ T i, K T → ProjCompat big small T i)
    (hnat : NatKeys K) {ρ : BVarIdx → V} :
    ∀ {es : List (Expr .anon)} {vs : List V}, DenotesList cval small φ ρ es vs →
      (∀ e ∈ es, RefsInL K e) → DenotesList cval big φ ρ es vs := by
  intro es vs h
  induction h with
  | nil => exact fun _ => .nil
  | cons he _ ih =>
    intro hK
    exact .cons (denotes_compat_bwd hfind hproj hnat he (hK _ (by simp)))
      (ih fun e he' => hK e (by simp [he']))

theorem fits_compat_bwd {cval : Key .anon → (LevelParam → Nat) → V} {big small : Env .anon}
    {φ : LevelParam → Nat} {K : Key .anon → Prop}
    (hfind : ∀ n, K n → ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧
      ConstCompat c_b c_s)
    (hproj : ∀ T i, K T → ProjCompat big small T i)
    (hnat : NatKeys K) :
    ∀ {ρ ρ' : BVarIdx → V} {T R : Expr .anon} {xs : List V},
      Fits cval small φ ρ T xs ρ' R → RefsInL K T →
      Fits cval big φ ρ T xs ρ' R ∧ RefsInL K R := by
  intro ρ ρ' T R xs h
  induction h with
  | nil => exact fun hK => ⟨.nil, hK⟩
  | cons hA hx _ ih =>
    intro hK
    obtain ⟨h1, h2⟩ := ih hK.2
    exact ⟨.cons (denotes_compat_bwd hfind hproj hnat hA hK.1) hx h1, h2⟩

theorem gradedBy_compat_fwd {cval : Key .anon → (LevelParam → Nat) → V} {big small : Env .anon}
    {φ : LevelParam → Nat} {K : Key .anon → Prop}
    (hfind : ∀ n, K n → ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧
      ConstCompat c_b c_s)
    (hproj : ∀ T i, K T → ProjCompat big small T i)
    (hnat : NatKeys K) :
    ∀ {e : Expr .anon} {ρ : BVarIdx → V},
      GradedBy (Denotes cval big φ) ρ e → RefsInL K e →
      GradedBy (Denotes cval small φ) ρ e := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    obtain ⟨hf, ha, r, A, F, X, B, hF, hX, hmem, hx, h0⟩ := h
    exact ⟨ihf hf hK.1, iha ha hK.2, r, A, F, X, B, denotes_compat_fwd hfind hproj hnat hF hK.1,
      denotes_compat_fwd hfind hproj hnat hX hK.2, hmem, hx, h0⟩
  | lam ty b m ihty ihb =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    exact ⟨ihty h.1 hK.1, fun A hA x hx =>
      ihb (h.2 A (denotes_compat_bwd hfind hproj hnat hA hK.1) x hx) hK.2⟩
  | forallE ty b m ihty ihb =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    exact ⟨ihty h.1 hK.1, fun A hA x hx =>
      ihb (h.2 A (denotes_compat_bwd hfind hproj hnat hA hK.1) x hx) hK.2⟩
  | proj s i e ih =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    exact ih h hK.2
  | bvar _ => intro _ _ _; trivial
  | fvar _ _ _ => intro _ _ _; trivial
  | sort _ => intro _ _ _; trivial
  | const _ _ => intro _ _ _; trivial
  | letE _ _ _ _ _ _ _ => intro _ _ _; trivial
  | lit _ => intro _ _ _; trivial

/-- **Compatible literal-aware model restriction**: a model of `big` restricts to `small` when
every constant of `small` matches one of `big` up to `ConstCompat` (definitions up to hint,
projection tables up to guard strengthening), `big` has distinct names, projection tables agree
up to `ProjCompat` on `KeysOf small`, and `ReadClosed small` holds. -/
def restrictLitCompat {big small : Env .anon} (M : Model V big)
    (hnd : (big.consts.map (·.name)).Nodup)
    (hsub : ∀ c ∈ small.consts, ∃ c' ∈ big.consts, ConstCompat c' c)
    (hproj : ∀ T i, KeysOf small T → ProjCompat big small T i)
    (hclosed : ReadClosed small) : Model V small :=
  let hKof : ∀ {n : Key .anon} {ci : ConstantInfo .anon},
      small.find? n = some ci → KeysOf small n := fun {n ci} hf =>
    ⟨ci, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  let hfind : ∀ n, KeysOf small n →
      ∃ c_b c_s, big.find? n = some c_b ∧ small.find? n = some c_s ∧ ConstCompat c_b c_s := by
    rintro n ⟨c, hc, rfl⟩
    cases hs : small.find? c.name with
    | none =>
      unfold Env.find? at hs
      have := List.find?_eq_none.mp hs c hc
      simp at this
    | some c_s =>
      obtain ⟨c_b, hb, hcomp⟩ := findCompat_of_sub hnd hsub c.name c_s hs
      exact ⟨c_b, c_s, hb, rfl, hcomp⟩
  let hnat := hclosed.1
  let htype := hclosed.2.1
  let hvalue := hclosed.2.2.1
  let hrhs := hclosed.2.2.2.1
  let hF := hclosed.2.2.2.2.1
  let hE := hclosed.2.2.2.2.2.1
  let hbool := hclosed.2.2.2.2.2.2.1
  let hctor := hclosed.2.2.2.2.2.2.2.1
  let hbody := hclosed.2.2.2.2.2.2.2.2
  { cval := M.cval
    mem := fun c hc φ ρ => by
      obtain ⟨c_b, hm_b, hcomp⟩ := hsub c hc
      obtain ⟨T, hT, hm⟩ := M.mem c_b hm_b φ ρ
      rw [← hcomp.toConstantVal_eq] at hT
      rw [← hcomp.name_eq] at hm
      exact ⟨T, denotes_compat_fwd hfind hproj hnat hT (htype c hc), hm⟩
    false_empty := fun φ ρ F h =>
      M.false_empty φ ρ F (denotes_compat_bwd hfind hproj hnat h hF)
    eq_equality := fun u φ ρ E A a b h =>
      M.eq_equality u φ ρ E A a b (denotes_compat_bwd hfind hproj hnat h hE)
    punit_unit := by
      intro us vs φ ψ ρ ρ' P Q x y hP hQ hx hy
      obtain ⟨ci, hf⟩ := hP.const_stored
      have hK : KeysOf small punitName := hKof hf
      exact M.punit_unit us vs φ ψ ρ ρ' P Q x y
        (denotes_compat_bwd hfind hproj hnat hP hK)
        (denotes_compat_bwd hfind hproj hnat hQ hK) hx hy
    defn_value := fun cv value hint hc φ ρ => by
      obtain ⟨c_b, hm_b, hcomp⟩ := hsub (.defnInfo cv value hint) hc
      rcases hcomp with h1 | ⟨cv', v', hb, hs, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
      · subst h1
        exact denotes_compat_fwd hfind hproj hnat
          (M.defn_value cv value hint hm_b φ ρ) (hvalue cv value hint hc)
      · cases h2
        exact denotes_compat_fwd hfind hproj hnat
          (M.defn_value cv value hb hm_b φ ρ) (hvalue cv value hint hc)
      · cases h2
    cval_params := fun n ci h φ₁ φ₂ agree => by
      obtain ⟨c_b, hb, hcomp⟩ := findCompat_of_sub hnd hsub n ci h
      rw [hcomp.toConstantVal_eq] at agree
      exact M.cval_params n c_b hb φ₁ φ₂ agree
    iota_rule := by
      intro r cv mI rP rules rl hf hrl cvC nP nF hC us φ ρ σ σC xs ys dom body RC m D ls R K' X
        hus hxs hys hR hfitR hdomFn hX hK hfitC hmaj hpar hidx
      have hmR := List.mem_of_find?_eq_some hf
      have hmC := List.mem_of_find?_eq_some hC
      have hKr := hKof hf
      have hKc := hKof hC
      obtain ⟨cR_b, hfR_b, hcompR⟩ := findCompat_of_sub hnd hsub r _ hf
      obtain ⟨cC_b, hfC_b, hcompC⟩ := findCompat_of_sub hnd hsub rl.ctor _ hC
      have heqR : ConstantInfo.recInfo cv mI rP rules = cR_b := by
        rcases hcompR with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      have heqC : ConstantInfo.ctorInfo cvC nP nF = cC_b := by
        rcases hcompC with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      subst heqR heqC
      obtain ⟨hfitR', hresR⟩ := fits_compat_bwd hfind hproj hnat hfitR
        (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ hmR))
      have hdomK : RefsInL (KeysOf small) dom := hresR.1
      obtain ⟨hfitC', hresC⟩ := fits_compat_bwd hfind hproj hnat hfitC
        (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ hmC))
      obtain ⟨H, hH, hgH, hspH, heq⟩ := M.iota_rule r cv mI rP rules rl hfR_b hrl cvC nP nF hfC_b
        us φ ρ σ σC xs ys dom body RC m D ls R K' X hus hxs hys
        (denotes_compat_bwd hfind hproj hnat hR hKr) hfitR' hdomFn
        (denotes_compat_bwd hfind hproj hnat hX hdomK)
        (denotes_compat_bwd hfind hproj hnat hK hKc) hfitC' hmaj
        (fun hc => denotesList_compat_bwd hfind hproj hnat (hpar hc)
          (fun e he => IxCC.Correct.Lit.refsInL_getAppArgs hdomK e (List.mem_of_mem_take he)))
        (fun hm => denotesList_compat_bwd hfind hproj hnat (hidx hm)
          (fun e he => IxCC.Correct.Lit.refsInL_getAppArgs hresC e (List.mem_of_mem_drop he)))
      have hrefs := IxCC.Correct.Lit.refsInL_instantiateLevelParams cv.levelParams us
        (hrhs cv mI rP rules hmR rl hrl)
      exact ⟨H, denotes_compat_fwd hfind hproj hnat hH hrefs,
        gradedBy_compat_fwd hfind hproj hnat hgH hrefs, hspH, heq⟩
    unit_like := by
      intro T cvT caps hf hu us φ ρ σ ts R F x y hus hts hF hfit hx hy
      have hmT := List.mem_of_find?_eq_some hf
      have hKT := hKof hf
      obtain ⟨cT_b, hfT_b, hcompT⟩ := findCompat_of_sub hnd hsub T _ hf
      have heqT : ConstantInfo.indInfo cvT caps = cT_b := by
        rcases hcompT with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      subst heqT
      obtain ⟨hfit', -⟩ := fits_compat_bwd hfind hproj hnat hfit
        (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ hmT))
      exact M.unit_like T cvT caps hfT_b hu us φ ρ σ ts R F x y hus hts
        (denotes_compat_bwd hfind hproj hnat hF hKT) hfit' hx hy
    proj_law := by
      intro T i entry cvT capsT hfP hfT
      have hmT := List.mem_of_find?_eq_some hfT
      have hKT := hKof hfT
      have hKC := hctor T i entry hfP hKT
      obtain ⟨cT_b, hfT_b, hcompT⟩ := findCompat_of_sub hnd hsub T _ hfT
      have heqT : ConstantInfo.indInfo cvT capsT = cT_b := by
        rcases hcompT with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      subst heqT
      rcases hproj T i hKT with ⟨hsn, _⟩ |
        ⟨eb, es, hfb, hfs, _, _, hlps, hnP, hct, hnF, _, hss, hoff, hgrd⟩
      · rw [hfP] at hsn; cases hsn
      · rw [hfP] at hfs; cases hfs
        obtain ⟨hlpsT, cvC, hfC_b, hlpsC, hresC, hlaws⟩ := M.proj_law T i eb cvT capsT hfb hfT_b
        obtain ⟨cC_b, cC_s, hfbC, hfsC, hcompC⟩ := hfind entry.ctor hKC
        rw [hct, hfC_b] at hfbC
        cases hfbC
        have heqC : cC_s = .ctorInfo cvC eb.numParams eb.numFields := by
          rcases hcompC with h1 | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, h2, _, _⟩
          · exact h1
          · cases h2
          · cases h2
        subst heqC
        have hfC_s : small.find? entry.ctor = some (.ctorInfo cvC entry.numParams entry.numFields) := by
          rw [hnP, hnF]; exact hfsC
        have hmC := List.mem_of_find?_eq_some hfC_s
        refine ⟨hlpsT.trans hlps.symm, cvC, hfC_s, hlpsC.trans hlps.symm, ?_, ?_⟩
        · rw [hlps, hnP, hnF]; exact hresC
        · intro us φ ρ Fd Kd hus hFd hKd
          rw [hlps] at hus
          obtain ⟨hι, hη⟩ := hlaws us φ ρ Fd Kd hus
            (denotes_compat_bwd hfind hproj hnat hFd hKT)
            (denotes_compat_bwd hfind hproj hnat (by rw [← hct]; exact hKd) (by rw [← hct]; exact hKC))
          refine ⟨fun hg σ R ys hys hfit => ?_, fun hoff' σ R ts x hts hfit hx => ?_⟩
          · rw [projVal_eq_of_off hoff, hnP]
            refine hι (fun hs0 => by
                have hs0' : Level.eval (Level.substFn φ entry.levelParams us) entry.structSort = 0 := by
                  rw [hss, hlps]; exact hs0
                have hfb0 := hgrd (Level.substFn φ entry.levelParams us) hs0' (hg hs0')
                rwa [hlps] at hfb0)
              σ R ys (by rw [← hnP, ← hnF]; exact hys) ?_
            exact (fits_compat_bwd hfind hproj hnat hfit
              (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ hmC))).1
          · rw [hoff, hnF]
            exact hη (by rw [← hoff]; exact hoff') σ R ts x (by rw [← hnP]; exact hts)
              (fits_compat_bwd hfind hproj hnat hfit
                (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ hmT))).1 hx
    proj_type := by
      intro T i entry hfP us φ ρ F ts x hus hF hg hts hok hx
      obtain ⟨ci, hfT⟩ := hF.const_stored
      have hKT := hKof hfT
      rcases hproj T i hKT with ⟨hsn, _⟩ |
        ⟨eb, es, hfb, hfs, _, _, hlps, hnP, _, _, hbd, hss, hoff, hgrd⟩
      · rw [hfP] at hsn; cases hsn
      · rw [hfP] at hfs; cases hfs
        obtain ⟨B, hB, hgB, hmB⟩ := M.proj_type T i eb hfb us φ ρ F ts x
          (by rw [← hlps]; exact hus)
          (denotes_compat_bwd hfind hproj hnat hF hKT)
          (fun hs0 => by
            have hs0' : Level.eval (Level.substFn φ entry.levelParams us) entry.structSort = 0 := by
              rw [hss, hlps]; exact hs0
            have hfb0 := hgrd (Level.substFn φ entry.levelParams us) hs0' (hg hs0')
            rwa [hlps] at hfb0)
          (by rw [← hnP]; exact hts) hok hx
        have hK := IxCC.Correct.Lit.refsInL_instantiateLevelParams entry.levelParams us
          (hbody T i entry hfP hKT)
        rw [← hbd, ← hlps] at hB hgB
        rw [← projVal_eq_of_off hoff] at hmB
        exact ⟨B, denotes_compat_fwd hfind hproj hnat hB hK,
          gradedBy_compat_fwd hfind hproj hnat hgB hK, hmB⟩
    eta_fn := by
      intro T cvT caps C hf heta hres hC hresC hCst hslots us φ ρ σ R ts x hus hts hfit hx
      obtain ⟨cT_b, hfT_b, hcompT⟩ := findCompat_of_sub hnd hsub T _ hf
      have heqT : ConstantInfo.indInfo cvT caps = cT_b := by
        rcases hcompT with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      subst heqT
      obtain ⟨cvC, nP, nF, hfC⟩ := hCst
      obtain ⟨cC_b, hfC_b, hcompC⟩ := findCompat_of_sub hnd hsub C _ hfC
      have heqC : ConstantInfo.ctorInfo cvC nP nF = cC_b := by
        rcases hcompC with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
        · exact h1
        · cases h2
        · cases h2
      subst heqC
      obtain ⟨hfit', -⟩ := fits_compat_bwd hfind hproj hnat hfit
        (IxCC.Correct.Lit.refsInL_instantiateLevelParams _ _ (htype _ (List.mem_of_find?_eq_some hf)))
      exact M.eta_fn T cvT caps C hfT_b heta hres hC hresC ⟨cvC, nP, nF, hfC_b⟩
        (fun j hj => by
          obtain ⟨cv, mI, rP, rules, hj'⟩ := hslots j hj
          obtain ⟨cR_b, hfR_b, hcompR⟩ := findCompat_of_sub hnd hsub _ _ hj'
          have heqR : ConstantInfo.recInfo cv mI rP rules = cR_b := by
            rcases hcompR with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
            · exact h1
            · cases h2
            · cases h2
          subst heqR
          exact ⟨cv, mI, rP, rules, hfR_b⟩)
        us φ ρ σ R ts x hus hts hfit' hx
    lit_ops := by
      obtain ⟨hpred, harith, hcmp⟩ := M.lit_ops
      refine ⟨fun cv v hint hf φ ρ a X h => ?_, fun c f hc cv v hint hf φ ρ a b X h => ?_,
        fun c f hc cv v hint hf φ ρ a b X h => ?_⟩
      · have hK := hKof hf
        obtain ⟨c_b, hfb, hcomp⟩ := findCompat_of_sub hnd hsub natPredName _ hf
        rcases hcomp with h1 | ⟨cv', v', hb, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
        · subst h1
          exact denotes_compat_fwd hfind hproj hnat
            (hpred cv v hint hfb φ ρ a X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            (by simp only [RefsInL])
        · cases h2
          exact denotes_compat_fwd hfind hproj hnat
            (hpred cv v hb hfb φ ρ a X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            (by simp only [RefsInL])
        · cases h2
      · have hK := hKof hf
        obtain ⟨c_b, hfb, hcomp⟩ := findCompat_of_sub hnd hsub c _ hf
        rcases hcomp with h1 | ⟨cv', v', hb, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
        · subst h1
          exact denotes_compat_fwd hfind hproj hnat
            (harith c f hc cv v hint hfb φ ρ a b X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            (by simp only [RefsInL])
        · cases h2
          exact denotes_compat_fwd hfind hproj hnat
            (harith c f hc cv v hb hfb φ ρ a b X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            (by simp only [RefsInL])
        · cases h2
      · have hK := hKof hf
        obtain ⟨c_b, hfb, hcomp⟩ := findCompat_of_sub hnd hsub c _ hf
        have hres : RefsInL (KeysOf small)
            (.const (if f a b = true then boolTrueName else boolFalseName) []) := by
          show KeysOf small (if f a b = true then boolTrueName else boolFalseName)
          split
          · exact hbool.1
          · exact hbool.2
        rcases hcomp with h1 | ⟨cv', v', hb, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
        · subst h1
          exact denotes_compat_fwd hfind hproj hnat
            (hcmp c f hc cv v hint hfb φ ρ a b X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            hres
        · cases h2
          exact denotes_compat_fwd hfind hproj hnat
            (hcmp c f hc cv v hb hfb φ ρ a b X
              (denotes_compat_bwd hfind hproj hnat h (by simp only [RefsInL, and_true]; exact hK)))
            hres
        · cases h2
    nat_add := by
      have hKc : ∀ {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n : Key .anon} {us : List Level}
          {X : V}, Denotes M.cval small φ ρ (.const n us) X → KeysOf small n := by
        intro φ ρ n us X h
        cases h with
        | const hf _ => exact hKof hf
      intro cv v hint hf φ ρ N Z S A hN hZ hS hA
      obtain ⟨c_b, hfb, hcomp⟩ := findCompat_of_sub hnd hsub natAddName _ hf
      rcases hcomp with h1 | ⟨cv', v', hb, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
      · subst h1
        exact M.nat_add cv v hint hfb φ ρ N Z S A
          (denotes_compat_bwd hfind hproj hnat hN (hKc hN))
          (denotes_compat_bwd hfind hproj hnat hZ (hKc hZ))
          (denotes_compat_bwd hfind hproj hnat hS (hKc hS))
          (denotes_compat_bwd hfind hproj hnat hA (hKc hA))
      · cases h2
        exact M.nat_add cv v hb hfb φ ρ N Z S A
          (denotes_compat_bwd hfind hproj hnat hN (hKc hN))
          (denotes_compat_bwd hfind hproj hnat hZ (hKc hZ))
          (denotes_compat_bwd hfind hproj hnat hS (hKc hS))
          (denotes_compat_bwd hfind hproj hnat hA (hKc hA))
      · cases h2
    graded := by
      intro c hc φ ρ
      obtain ⟨c_b, hm_b, hcomp⟩ := hsub c hc
      obtain ⟨hty, hval⟩ := M.graded c_b hm_b φ ρ
      rw [← hcomp.toConstantVal_eq] at hty
      refine ⟨gradedBy_compat_fwd hfind hproj hnat hty (htype c hc), ?_⟩
      intro cv value hint hceq
      subst hceq
      rcases hcomp with h1 | ⟨cv', v', hb, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
      · subst h1
        exact gradedBy_compat_fwd hfind hproj hnat (hval cv value hint rfl) (hvalue cv value hint hc)
      · cases h2
        exact gradedBy_compat_fwd hfind hproj hnat (hval cv value hb rfl) (hvalue cv value hint hc)
      · cases h2 }

end CompatModel

/-- **Compatible model transport in every set theory.** -/
theorem hasModel_of_compat {big small : Env .anon}
    (hnd : (big.consts.map (·.name)).Nodup)
    (hsub : ∀ c ∈ small.consts, ∃ c' ∈ big.consts, ConstCompat c' c)
    (hproj : ∀ T i, KeysOf small T → ProjCompat big small T i)
    (hclosed : ReadClosed small) (hM : HasModel.{u} big) : HasModel.{u} small := by
  intro V _
  obtain ⟨M⟩ := hM V
  exact ⟨restrictLitCompat M hnd hsub hproj hclosed⟩

/-! ## Record and table agreement, and the Bridge V3 theorems (`aligned_bridge_of_keptExact`) -/

/-- Under no collision with the view, every record loaded in `E₀` or `R` at an address of `env`
carries `env`'s exact bytes, so its exact decoding (`storeOver E₀ R`) equals `env`'s exact
decoding (`recordOf (ixonEnvOf env)`). -/
theorem storeOver_agrees_bytes {V : IxVM.Refinement.View} {env : IxCC.Ixon.V3.Env}
    {callsA callsB : Calls} {E₀ R : _root_.Ixon.Env}
    (hV : ViewHolds V env) (hLA : IxVM.Consistency.LoadedBy callsA E₀)
    (hLB : IxVM.Consistency.LoadedBy callsB R)
    (hno : ¬ V.HashedCollision [] (callsA ++ callsB)) :
    ∀ x ∈ (IxCC.Src.KernelFront.recordsOf env).toList,
      (∀ lc, E₀.consts.get? x.1 = some lc → lc.rawBytes = x.2) ∧
      (∀ lc, R.consts.get? x.1 = some lc → lc.rawBytes = x.2) := by
  have hnoA : ¬ V.HashedCollision [] callsA := fun hc =>
    hno (IxVM.Consistency.hashedCollision_mono (fun _ h => Or.inl h)
      (fun _ hm => List.mem_append_left callsB hm) hc)
  have hnoB : ¬ V.HashedCollision [] callsB := fun hc =>
    hno (IxVM.Consistency.hashedCollision_mono (fun _ h => Or.inl h)
      (fun _ hm => List.mem_append_right callsA hm) hc)
  intro x hx
  exact ⟨loaded_record_agrees hV hLA hnoA x hx, loaded_record_agrees hV hLB hnoB x hx⟩

/-- Under no collision with the view, every blob loaded in `E₀` or `R` at an address of `env`
equals `env`'s blob. -/
theorem blobOver_agrees_bytes {V : IxVM.Refinement.View} {env : IxCC.Ixon.V3.Env}
    {callsA callsB : Calls} {E₀ R : _root_.Ixon.Env}
    (hV : ViewHolds V env) (hLA : IxVM.Consistency.LoadedBy callsA E₀)
    (hLB : IxVM.Consistency.LoadedBy callsB R)
    (hno : ¬ V.HashedCollision [] (callsA ++ callsB)) :
    ∀ x ∈ IxCC.Src.KernelFront.blobsOf env,
      (∀ bs, E₀.blobs.get? x.1 = some bs → bs = x.2) ∧
      (∀ bs, R.blobs.get? x.1 = some bs → bs = x.2) := by
  have hnoA : ¬ V.HashedCollision [] callsA := fun hc =>
    hno (IxVM.Consistency.hashedCollision_mono (fun _ h => Or.inl h)
      (fun _ hm => List.mem_append_left callsB hm) hc)
  have hnoB : ¬ V.HashedCollision [] callsB := fun hc =>
    hno (IxVM.Consistency.hashedCollision_mono (fun _ h => Or.inl h)
      (fun _ hm => List.mem_append_right callsA hm) hc)
  intro x hx
  exact ⟨loaded_blob_agrees hV hLA hnoA x hx, loaded_blob_agrees hV hLB hnoB x hx⟩

/-- `RefsInL` is preserved by `Expr.piResult`. -/
theorem refsInL_piResult {K : Key .anon → Prop} :
    ∀ {e : Expr .anon}, RefsInL K e → RefsInL K e.piResult
  | .forallE _ b _, h => refsInL_piResult (e := b) h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lit _, h
  | .app _ _, h | .lam _ _ _, h | .letE _ _ _ _, h | .proj _ _ _, h => h

/-- `RefsInL` is preserved by `Expr.getAppFn`. -/
theorem refsInL_getAppFn {K : Key .anon → Prop} :
    ∀ {e : Expr .anon}, RefsInL K e → RefsInL K e.getAppFn
  | .app f _, h => refsInL_getAppFn (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lit _, h
  | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h | .proj _ _ _, h => h

/-- A lookup in `env` at a key `KeysOf env k` is `some`. -/
theorem find?_isSome_of_keysOf {env : Env .anon} {k : Key .anon} (h : KeysOf env k) :
    ∃ ci, env.find? k = some ci := by
  obtain ⟨c, hc, rfl⟩ := h
  cases hf : env.find? c.name with
  | none =>
    unfold Env.find? at hf
    have := List.find?_eq_none.mp hf c hc
    simp at this
  | some ci => exact ⟨ci, rfl⟩

/-- `ConstCompat` at a non-definition, non-table constant is literal equality. -/
theorem ConstCompat.eq_of_ctor {big : ConstantInfo .anon} {cv : ConstantVal .anon} {nP nF : Nat}
    (h : ConstCompat big (.ctorInfo cv nP nF)) : big = .ctorInfo cv nP nF := by
  rcases h with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
  · exact h1.symm
  · cases h2
  · cases h2

theorem ConstCompat.eq_of_ind {big : ConstantInfo .anon} {cv : ConstantVal .anon}
    {caps : IndCaps .anon} (h : ConstCompat big (.indInfo cv caps)) : big = .indInfo cv caps := by
  rcases h with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
  · exact h1.symm
  · cases h2
  · cases h2

theorem ConstCompat.eq_of_rec {big : ConstantInfo .anon} {cv : ConstantVal .anon}
    {mI rP : Nat} {rules : List (RecRule .anon)}
    (h : ConstCompat big (.recInfo cv mI rP rules)) : big = .recInfo cv mI rP rules := by
  rcases h with h1 | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
  · exact h1.symm
  · cases h2
  · cases h2

/-- `alignRecRules` produces equal rule lists when `env₁` and `env₂` agree via `FindCompat` on
all keys of `env₂` and every constructor type of `env₂` mentions only keys of `env₂`. -/
theorem alignRecRules_compat_eq {env₁ env₂ : Env .anon}
    (hfind : ∀ k, FindCompat env₁ env₂ k)
    (hclosed : ∀ c ∈ env₂.consts, RefsInL (KeysOf env₂) c.toConstantVal.type)
    {recName : Key .anon} {lps : List LevelParam} {mI rP : Nat} {ty' : Expr .anon} :
    ∀ {rules : List (RecRule .anon)} {pRules : List (List RawDatum)} {rs₁ rs₂ : List (RecRule .anon)},
      alignRecRules env₁.find? recName lps mI rP ty' rules pRules = some rs₁ →
      alignRecRules env₂.find? recName lps mI rP ty' rules pRules = some rs₂ →
      rs₁ = rs₂ := by
  intro rules
  induction rules with
  | nil =>
    intro pRules rs₁ rs₂ hr1 hr2
    cases pRules with
    | nil =>
      simp only [alignRecRules, Option.some.injEq] at hr1 hr2
      exact hr1.symm.trans hr2
    | cons _ _ => simp [alignRecRules] at hr1
  | cons rl rls ih =>
    intro pRules rs₁ rs₂ hr1 hr2
    cases pRules with
    | nil => simp [alignRecRules] at hr1
    | cons p ps =>
      simp only [alignRecRules] at hr1 hr2
      cases ha : alignExpr lps p rl.rhs with
      | none => rw [ha] at hr1; cases hr1
      | some rhs' =>
        rw [ha] at hr1 hr2
        cases hf2 : env₂.find? rl.ctor with
        | none => rw [hf2] at hr2; cases hr2
        | some cC =>
          rw [hf2] at hr2
          cases cC with
          | ctorInfo cvC nP nF =>
            obtain ⟨cC1, hf1, hcompC⟩ := hfind rl.ctor _ hf2
            obtain rfl := hcompC.eq_of_ctor
            rw [hf1] at hr1
            dsimp only at hr1 hr2
            cases hrest2 : alignRecRules env₂.find? recName lps mI rP ty' rls ps with
            | none => rw [hrest2] at hr2; cases hr2
            | some rest2 =>
              rw [hrest2] at hr2
              cases hrest1 : alignRecRules env₁.find? recName lps mI rP ty' rls ps with
              | none => rw [hrest1] at hr1; cases hr1
              | some rest1 =>
                rw [hrest1] at hr1
                simp only [Option.some.injEq] at hr1 hr2
                subst hr1 hr2
                have hrest_eq := ih hrest1 hrest2
                rw [hrest_eq]
                congr 1
                simp only [recRuleBits, recRuleKOf, recRuleEtaOf, hf1, hf2]
                cases hfn : (cvC.type.piResult).getAppFn with
                | const T _ =>
                  have hrefC : RefsInL (KeysOf env₂) cvC.type :=
                    hclosed _ (List.mem_of_find?_eq_some hf2)
                  have hKT : KeysOf env₂ T := by
                    have h1 := refsInL_getAppFn (refsInL_piResult hrefC)
                    rw [hfn] at h1
                    exact h1
                  obtain ⟨ciT2, hT2⟩ := find?_isSome_of_keysOf hKT
                  obtain ⟨ciT1, hT1, hcompT⟩ := hfind T ciT2 hT2
                  simp only [hT1, hT2]
                  cases ciT2 with
                  | indInfo cvT caps =>
                    obtain rfl := hcompT.eq_of_ind
                    rfl
                  | axiomInfo _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
                    rcases hcompT with rfl | ⟨_, _, _, _, _, hbad⟩ | ⟨_, _, _, hbad, _⟩
                    · rfl
                    · cases hbad
                    · cases hbad
                  | defnInfo _ _ _ =>
                    rcases hcompT with rfl | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, hbad, _⟩
                    · rfl
                    · rfl
                    · cases hbad
                  | projInfo _ =>
                    rcases hcompT with rfl | ⟨_, _, _, _, _, hbad⟩ | ⟨_, _, rfl, _, _⟩
                    · rfl
                    · cases hbad
                    · rfl
                | _ => rfl
          | _ => cases hr2

/-- `alignCI` on two readings satisfying `SameReading` produces `ConstCompat` results when
`env₁` and `env₂` satisfy `FindCompat` on all keys of `env₂`, `env₂`'s types are closed, and any
single-constructor inductive's constructor is present in `env₂`. -/
theorem alignCI_sameReading_compat {t : RoleTable} {plan? : Option ConstPlan}
    {env₁ env₂ : Env .anon} {ci₀₁ ci₀₂ ci₁ ci₂ : ConstantInfo .anon}
    (hsame : IxVM.Consistency.SameReading ci₀₁ ci₀₂)
    (hfind : ∀ k, FindCompat env₁ env₂ k)
    (hclosed : ∀ c ∈ env₂.consts, RefsInL (KeysOf env₂) c.toConstantVal.type)
    (hctor : ∀ pTy imeta ctorA nF, plan? = some (.ind pTy imeta) →
      imeta.singleCtor? = some (ctorA, nF) →
      ∃ cvC nP, env₂.find? (IxVM.Consistency.keyOf t ctorA) = some (.ctorInfo cvC nP nF))
    (h1 : alignCI t plan? env₁ ci₀₁ = some ci₁)
    (h2 : alignCI t plan? env₂ ci₀₂ = some ci₂) :
    ConstCompat ci₁ ci₂ := by
  cases hpl : plan? with
  | none => rw [hpl] at h1; simp [alignCI] at h1
  | some plan =>
    rw [hpl] at h1 h2
    rcases hsame with rfl | ⟨cv, v, hb, hs, rfl, rfl⟩ | ⟨cv, caps1, caps2, rfl, rfl⟩
    · -- Same declared constant `ci₀₁ = ci₀₂`.
      cases ci₀₁ with
      | axiomInfo cv =>
        cases plan with
        | axio pTy | defn pTy _ =>
          simp only [alignCI] at h1 h2
          rw [h1] at h2; exact Or.inl (Option.some.inj h2).symm
        | _ => simp [alignCI] at h1
      | defnInfo cv val hint =>
        cases plan with
        | defn pTy pVal =>
          simp only [alignCI] at h1 h2
          rw [h1] at h2; exact Or.inl (Option.some.inj h2).symm
        | _ => simp [alignCI] at h1
      | thmInfo cv val =>
        cases plan with
        | defn pTy pVal =>
          simp only [alignCI] at h1 h2
          rw [h1] at h2; exact Or.inl (Option.some.inj h2).symm
        | _ => simp [alignCI] at h1
      | ctorInfo cv nP nF =>
        cases plan with
        | ctor pTy =>
          simp only [alignCI] at h1 h2
          rw [h1] at h2; exact Or.inl (Option.some.inj h2).symm
        | _ => simp [alignCI] at h1
      | indInfo cv caps =>
        cases plan with
        | ind pTy imeta =>
          simp only [alignCI] at h1 h2
          cases ha : alignExpr cv.levelParams pTy cv.type with
          | none => rw [ha] at h1; cases h1
          | some ty' =>
            rw [ha] at h1 h2
            simp only [Option.some.injEq] at h1 h2
            subst h1 h2
            left
            congr 1
            unfold alignIndCaps
            cases hsc : imeta.singleCtor? with
            | none => rfl
            | some sc =>
              obtain ⟨ctorA, nF⟩ := sc
              obtain ⟨cvC, nP, hfc2⟩ := hctor pTy imeta ctorA nF hpl hsc
              obtain ⟨cC1, hfc1, hcompC⟩ := hfind _ _ hfc2
              obtain rfl := hcompC.eq_of_ctor
              dsimp only
              rw [hfc1, hfc2]
        | _ => simp [alignCI] at h1
      | recInfo cv mI rP rules =>
        cases plan with
        | recr pTy pRules =>
          simp only [alignCI] at h1 h2
          cases ha : alignExpr cv.levelParams pTy cv.type with
          | none => rw [ha] at h1; cases h1
          | some ty' =>
            rw [ha] at h1 h2
            dsimp only at h1 h2
            cases hr1 : alignRecRules env₁.find? cv.name cv.levelParams mI rP ty' rules pRules with
            | none => rw [hr1] at h1; cases h1
            | some rs1 =>
              cases hr2 : alignRecRules env₂.find? cv.name cv.levelParams mI rP ty' rules pRules with
              | none => rw [hr2] at h2; cases h2
              | some rs2 =>
                rw [hr1] at h1; rw [hr2] at h2
                simp only [Option.some.injEq] at h1 h2
                subst h1 h2
                have hrs := alignRecRules_compat_eq hfind hclosed hr1 hr2
                exact Or.inl (by rw [hrs])
        | _ => simp [alignCI] at h1
      | projInfo _ => simp [alignCI] at h1
    · -- Same definition up to reducibility hint.
      cases plan with
      | defn pTy pVal =>
        simp only [alignCI] at h1 h2
        cases ha : alignExpr cv.levelParams pTy cv.type with
        | none => rw [ha] at h1; cases h1
        | some ty' =>
          rw [ha] at h1 h2
          cases hv : alignExpr cv.levelParams pVal v with
          | none => rw [hv] at h1; cases h1
          | some val' =>
            rw [hv] at h1 h2
            simp only [Option.some.injEq] at h1 h2
            subst h1 h2
            exact Or.inr (Or.inl ⟨⟨cv.name, cv.levelParams, ty'⟩, val', hb, hs, rfl, rfl⟩)
      | _ => simp [alignCI] at h1
    · -- Same inductive up to placeholder `IndCaps`.
      cases plan with
      | ind pTy imeta =>
        simp only [alignCI] at h1 h2
        cases ha : alignExpr cv.levelParams pTy cv.type with
        | none => rw [ha] at h1; cases h1
        | some ty' =>
          rw [ha] at h1 h2
          simp only [Option.some.injEq] at h1 h2
          subst h1 h2
          left
          congr 1
          unfold alignIndCaps
          cases hsc : imeta.singleCtor? with
          | none => rfl
          | some sc =>
            obtain ⟨ctorA, nF⟩ := sc
            obtain ⟨cvC, nP, hfc2⟩ := hctor pTy imeta ctorA nF hpl hsc
            obtain ⟨cC1, hfc1, hcompC⟩ := hfind _ _ hfc2
            obtain rfl := hcompC.eq_of_ctor
            dsimp only
            rw [hfc1, hfc2]
      | _ => simp [alignCI] at h1

/-- `ReadsIn` assigns a constant the key `keyOf t a`. -/
theorem readsIn_name_eq {t : RoleTable} {store : Reader.Store}
    {blob : _root_.Address → Option ByteArray} {a : _root_.Address} {ci₀ : ConstantInfo .anon}
    (h : IxVM.Consistency.ReadsIn t store blob a ci₀) :
    ci₀.name = IxVM.Consistency.keyOf t a := by
  obtain ⟨c, -, hr⟩ := h
  generalize c.info = info at hr
  cases info with
  | defn d =>
    obtain ⟨-, _, _, -, -, hs⟩ := hr
    cases hk : d.kind <;> rw [hk] at hs
    · obtain ⟨_, rfl⟩ := hs; rfl
    · subst hs; rfl
    · subst hs; rfl
  | axio ax =>
    obtain ⟨-, -, _, -, rfl⟩ := hr; rfl
  | quot q =>
    obtain ⟨ty, -, hpin, hslot⟩ := hr
    have hq : ∀ s ci, (BasisKind.quotK.declsA : List (ConstantInfo .anon))[s]? = some ci →
        ((BasisKind.quotK.decls : List (ConstantInfo .anon)).getD s (.axiomInfo default)).toConstantVal.name =
          ci.name := by
      intro s ci hs
      rcases s with _ | _ | _ | _ | _ | s <;>
        simp [BasisKind.declsA, BasisKind.decls, quotBasis] at hs ⊢ <;>
        subst hs <;> rfl
    have hcn : ConstantVal.canonEq ⟨IxVM.Consistency.keyOf t a, List.range q.lvls.toNat, ty⟩
        ((BasisKind.quotK.decls.getD (IxVM.Consistency.quotSlot q.kind).slot
          (.axiomInfo default)).toConstantVal) = true := hpin
    unfold ConstantVal.canonEq at hcn
    have hnm : (ConstantVal.canon ⟨IxVM.Consistency.keyOf t a, List.range q.lvls.toNat, ty⟩).name =
        (ConstantVal.canon ((BasisKind.quotK.decls.getD (IxVM.Consistency.quotSlot q.kind).slot
          (.axiomInfo default)).toConstantVal)).name :=
      congrArg ConstantVal.name (of_decide_eq_true hcn)
    have h1 := hq _ _ hslot
    exact h1.symm.trans hnm.symm
  | recr rc =>
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := hr; rfl
  | dPrj p =>
    obtain ⟨_, _, d, -, _, _, -, -, hs⟩ := hr
    cases hk : d.kind <;> rw [hk] at hs
    · obtain ⟨_, rfl⟩ := hs; rfl
    · subst hs; rfl
    · subst hs; rfl
  | iPrj p =>
    obtain ⟨_, _, _, -, _, _, -, rfl⟩ := hr; rfl
  | cPrj p =>
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, _, -, rfl⟩ := hr; rfl
  | rPrj p =>
    obtain ⟨_, _, _, -, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := hr
    rfl
  | muts _ => exact False.elim hr

/-- A pinned basis constant has a role key (never `.aux`), so it belongs to `claimedEnv envR`
whenever it belongs to `envR`. -/
theorem pinnedBasis_claimed {ci : ConstantInfo .anon} {envR : Env .anon}
    (hp : IxVM.Consistency.PinnedBasis ci) (hm : ci ∈ envR.consts) :
    ci ∈ (IxVM.Consistency.claimedEnv envR).consts := by
  obtain ⟨kind, hk⟩ := hp
  have hna : IxVM.Consistency.isModelAux ci = false := by
    cases kind <;>
      simp [BasisKind.declsA, eqA, eqReflA, eqRecA, natA, natZeroA, natSuccA, natRecA,
        punitA, punitUnitA, punitRecA, emptyA, emptyRecA, falseA, falseRecA,
        quotA, quotMkA, quotLiftA, quotIndA, quotSoundA] at hk
    all_goals rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  exact List.mem_filter.mpr ⟨hm, by simp [hna]⟩

private theorem pinnedBasis_name_not_aux {ci : ConstantInfo .anon}
    (hp : IxVM.Consistency.PinnedBasis ci) : ∀ k d, ci.name ≠ .aux k d := by
  obtain ⟨kind, hk⟩ := hp
  intro k d h
  cases kind <;>
    simp [BasisKind.declsA, eqA, eqReflA, eqRecA, natA, natZeroA, natSuccA, natRecA,
      punitA, punitUnitA, punitRecA, emptyA, emptyRecA, falseA, falseRecA,
      quotA, quotMkA, quotLiftA, quotIndA, quotSoundA] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [ConstantInfo.name, ConstantInfo.toConstantVal, roleKey] at h

private theorem pinnedBasis_ind_reserved {cvT : ConstantVal .anon} {capsT : IndCaps .anon}
    (hp : IxVM.Consistency.PinnedBasis (.indInfo cvT capsT)) :
    reservedBasisNames.contains cvT.name = true := by
  obtain ⟨kind, hk⟩ := hp
  cases kind <;>
    simp [BasisKind.declsA, eqA, eqReflA, eqRecA, natA, natZeroA, natSuccA, natRecA,
      punitA, punitUnitA, punitRecA, emptyA, emptyRecA, falseA, falseRecA,
      quotA, quotMkA, quotLiftA, quotIndA, quotSoundA] at hk
  all_goals (rcases hk with ⟨rfl, _⟩; decide)

/-- Every constant of `claimedEnv envR` that is also in `envR` with distinct names is found by
`claimedEnv envR` at the same value as `envR.find?`. -/
theorem claimedEnv_find?_of_mem {envR : Env .anon} (hnd : (envR.consts.map (·.name)).Nodup)
    {ci : ConstantInfo .anon} (hm : ci ∈ (IxVM.Consistency.claimedEnv envR).consts) :
    (IxVM.Consistency.claimedEnv envR).find? ci.name = some ci ∧
      envR.find? ci.name = some ci := by
  have hmR : ci ∈ envR.consts := (List.mem_filter.mp hm).1
  have hndC := claimedEnv_nodup hnd
  have hf : ∀ {e : Env .anon}, (e.consts.map (·.name)).Nodup → ci ∈ e.consts →
      e.find? ci.name = some ci := by
    intro e hnde hme
    cases h : e.find? ci.name with
    | none =>
      unfold Env.find? at h
      have := List.find?_eq_none.mp h ci hme
      simp at this
    | some ci' =>
      have hm' := List.mem_of_find?_eq_some h
      have hn' : ci'.name = ci.name := by simpa using List.find?_some h
      rw [IxVM.Consistency.eq_of_name_eq hnde hm' hme hn']
  exact ⟨hf hndC hm, hf hnd hmR⟩

/-- **A non-pinned seed constant's lookup in `claimedEnv envR` matches `alignCI` up to
`ConstCompat`**, directly from `KeptExactX`, `ConsistentReadOverAt`, and `ReadsIn.functional`.
For every non-definition constant (`.axiomInfo`, `.thmInfo`, `.indInfo`, `.ctorInfo`, `.recInfo`),
this yields literal equality `(claimedEnv envR).find? (keyOf t a') = some c`. -/
theorem aligned_lookup_of_keptExact {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hfind : ∀ k, FindCompat (IxVM.Consistency.claimedEnv envR) small k)
    (hclosed : ∀ c ∈ small.consts, RefsInL (KeysOf small) c.toConstantVal.type)
    {a a' : _root_.Address} (ha : a ∈ seeds) (hseed : IxVM.Consistency.SeedConstant E₀ a a')
    {ci₀ c : ConstantInfo .anon}
    (hreads : IxVM.Consistency.ReadsIn t (IxVM.Consistency.storeOver E₀ R)
      (IxVM.Consistency.blobOver E₀ R) a' ci₀)
    (hnotPin : ∀ ci, envR.find? (IxVM.Consistency.keyOf t a') = some ci →
      ¬ IxVM.Consistency.PinnedBasis ci)
    (hctor : ∀ pTy imeta ctorA nF,
      binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' = some (.ind pTy imeta) →
      imeta.singleCtor? = some (ctorA, nF) →
      ∃ cvC nP, small.find? (IxVM.Consistency.keyOf t ctorA) = some (.ctorInfo cvC nP nF))
    (halign : alignCI t (binderPlanAt (IxVM.Consistency.storeOver E₀ R) a') small ci₀ = some c) :
    ∃ ciR, (IxVM.Consistency.claimedEnv envR).find? (IxVM.Consistency.keyOf t a') = some ciR ∧
      ConstCompat ciR c := by
  obtain ⟨-, hnd, -, -, hseeds, -⟩ := hcro
  obtain ⟨ciR, hfindR, -⟩ := hseeds a ha a' hseed
  obtain ⟨hmC, hna⟩ := IxVM.Consistency.seed_claimed hfindR
  have hnR : ciR.name = IxVM.Consistency.keyOf t a' := by
    simpa using List.find?_some hfindR
  have hfindC : (IxVM.Consistency.claimedEnv envR).find? (IxVM.Consistency.keyOf t a') = some ciR := by
    rw [← hnR]
    exact (claimedEnv_find?_of_mem hnd hmC).1
  rcases hkx.1 ciR hmC with ⟨tbl, rfl, -⟩ | hpin | ⟨a_R, ci₀_R, hreadsR, halR⟩
  · exact absurd rfl (hna tbl.structName .projTable)
  · exact absurd hpin (hnotPin ciR hfindR)
  · have ha_eq : a_R = a' := by
      have h1 : ciR.name = IxVM.Consistency.keyOf t a_R :=
        (alignCI_name halR).trans (readsIn_name_eq hreadsR)
      exact IxVM.Consistency.keyOf_inj (RoleTable.check_nodup ht).1 (h1.symm.trans hnR)
    subst a_R
    have hsame : IxVM.Consistency.SameReading ci₀_R ci₀ :=
      IxVM.Consistency.ReadsIn.functional (RoleTable.check_nodup ht).1 hreadsR hreads
    have hcomp := alignCI_sameReading_compat hsame hfind hclosed hctor halR halign
    exact ⟨ciR, hfindC, hcomp⟩

/-- **Aligned provenance of `small` in native-only scope**: every constant of `small` is either
a `PinnedBasis` constant, a seed constant aligned from `storeOver E₀ R` / `blobOver E₀ R` (with
no `PinnedBasis` clash and with single-constructor inductives' constructors in `small`), or an
`alignedTableOf` projection table for a native 1-constructor index-free inductive stored in
`small`; and every native 1-constructor index-free inductive in `small` has its table in `small`. -/
structure AlignedProvenance (t : RoleTable) (R : _root_.Ixon.Env)
    (seeds : List _root_.Address) (E₀ : _root_.Ixon.Env) (small : Env .anon) : Prop where
  nodup : (small.consts.map (·.name)).Nodup
  /-- Every non-table, non-pinned constant of `small` is an aligned seed constant. -/
  consts_ok : ∀ c ∈ small.consts,
    IxVM.Consistency.PinnedBasis c ∨
    (∃ tbl, c = .projInfo tbl ∧
      ∃ cvT capsT cvC bs,
        small.find? tbl.structName = some (.indInfo cvT capsT) ∧
        reservedBasisNames.contains tbl.structName = false ∧
        capsT.etaCtor = some tbl.ctor ∧
        capsT.etaParams = tbl.numParams ∧
        capsT.etaFields = tbl.numFields ∧
        small.find? tbl.ctor = some (.ctorInfo cvC tbl.numParams tbl.numFields) ∧
        alignedTableOf cvT cvC tbl.numParams tbl.numFields = some tbl ∧
        cvT.type.stripPis tbl.numParams = some (bs, .sort tbl.structSort)) ∨
    ∃ a a' ci₀, a ∈ seeds ∧ IxVM.Consistency.SeedConstant E₀ a a' ∧
      c.name = IxVM.Consistency.keyOf t a' ∧
      (∀ kind : BasisKind, ∀ p ∈ (kind.declsA : List (ConstantInfo .anon)), p.name ≠ c.name) ∧
      IxVM.Consistency.ReadsIn t (IxVM.Consistency.storeOver E₀ R)
        (IxVM.Consistency.blobOver E₀ R) a' ci₀ ∧
      (∀ pTy imeta ctorA nF,
        binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' = some (.ind pTy imeta) →
        imeta.singleCtor? = some (ctorA, nF) →
        ∃ cvC nP, small.find? (IxVM.Consistency.keyOf t ctorA) = some (.ctorInfo cvC nP nF)) ∧
      alignCI t (binderPlanAt (IxVM.Consistency.storeOver E₀ R) a') small ci₀ = some c
  /-- Every native 1-constructor index-free inductive of `small` has its `alignedTableOf` table
  stored in `small`. -/
  tables_complete : ∀ T C cvT capsT cvC bs resSort bodies,
    small.find? T = some (.indInfo cvT capsT) →
    reservedBasisNames.contains T = false →
    capsT.etaCtor = some C →
    small.find? C = some (.ctorInfo cvC capsT.etaParams capsT.etaFields) →
    cvT.type.stripPis capsT.etaParams = some (bs, .sort resSort) →
    structProjBodies T capsT.etaParams capsT.etaFields cvC.type = some bodies →
    bodies.size = capsT.etaFields →
    ∃ tbl, small.find? (projTableName T) = some (.projInfo tbl)

/-- Helper: `alignedTableOf` produces a `ProjTable` whose guards are `.succ .zero` (never zero),
hence compatible with any `AlignedTable` of the same structure. -/
theorem constCompat_of_alignedTable {envR : Env .anon} {tbl_b tbl_s : ProjTable .anon}
    {cvT : ConstantVal .anon} {capsT : IndCaps .anon} {cvC : ConstantVal .anon}
    {bs : List (Expr .anon × BinderMeta)}
    (hA : AlignedTable envR tbl_b)
    (hsn : tbl_s.structName = tbl_b.structName)
    (hT : envR.find? tbl_s.structName = some (.indInfo cvT capsT))
    (hC : envR.find? tbl_s.ctor = some (.ctorInfo cvC tbl_s.numParams tbl_s.numFields))
    (hctor : capsT.etaCtor = some tbl_s.ctor)
    (hnP : capsT.etaParams = tbl_s.numParams)
    (hnF : capsT.etaFields = tbl_s.numFields)
    (hal : alignedTableOf cvT cvC tbl_s.numParams tbl_s.numFields = some tbl_s)
    (hstrip : cvT.type.stripPis tbl_s.numParams = some (bs, .sort tbl_s.structSort)) :
    ConstCompat (.projInfo tbl_b) (.projInfo tbl_s) := by
  obtain ⟨cvTb, capsTb, cvCb, bsb, hTb, -, hctb, hnPb, hnFb, hCb, hlpsb, hstripb, hbodsb, -, hoffb⟩ := hA
  rw [← hsn, hT] at hTb
  cases hTb
  have hct_eq : tbl_s.ctor = tbl_b.ctor := Option.some.inj (hctor.symm.trans hctb)
  have hnP_eq : tbl_s.numParams = tbl_b.numParams := hnP.symm.trans hnPb
  have hnF_eq : tbl_s.numFields = tbl_b.numFields := hnF.symm.trans hnFb
  rw [hct_eq, hnP_eq, hnF_eq] at hC
  rw [hC] at hCb
  cases hCb
  unfold alignedTableOf at hal
  rw [hstrip] at hal
  simp only at hal
  cases hbd : structProjBodies cvT.name tbl_s.numParams tbl_s.numFields cvC.type with
  | none => rw [hbd] at hal; cases hal
  | some bodies =>
    rw [hbd] at hal
    dsimp only at hal
    split at hal
    · simp only [Option.some.injEq] at hal
      have hss_eq : tbl_s.structSort = tbl_b.structSort := by
        rw [hnP_eq, hstripb] at hstrip
        exact (Expr.sort.inj (Prod.mk.inj (Option.some.inj hstrip)).2).symm
      have hbd_eq : tbl_s.bodies = tbl_b.bodies := by
        have hnameT : cvT.name = tbl_b.structName := by
          have := List.find?_some hT
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hsn] using this
        rw [hnameT, hnP_eq, hnF_eq] at hbd
        rw [hbd] at hbodsb
        have h1 : bodies = tbl_b.bodies := Option.some.inj hbodsb
        rw [← hal]
        exact h1
      have hlps_eq : tbl_s.levelParams = tbl_b.levelParams := by
        rw [← hal, hlpsb]
      have hoff_eq : tbl_s.off = tbl_b.off := by
        rw [← hal, hoffb]
      refine Or.inr (Or.inr ⟨tbl_b, tbl_s, rfl, rfl, hsn, hlps_eq, hnP_eq, hct_eq, hnF_eq,
        hbd_eq, hss_eq, hoff_eq, ?_⟩)
      intro i hi φ _ hguard
      have hrep : tbl_s.guards = List.replicate tbl_s.numFields (.succ .zero) := by
        rw [← hal]
      rw [hrep, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hguard
      simp [hi, Level.eval] at hguard
    · cases hal

/-- **Phase 1 of the aligned bridge**: for every non-recursor, non-inductive, non-table constant
(axioms, definitions, theorems, constructors) and every pinned basis constant of `small`,
`claimedEnv envR` holds a `ConstCompat` match (literal equality except possibly definition hints). -/
theorem aligned_nonDep_compat {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    {c : ConstantInfo .anon} (hc : c ∈ small.consts)
    (hkind : (∃ cv, c = .axiomInfo cv) ∨ (∃ cv v h, c = .defnInfo cv v h) ∨
      (∃ cv v, c = .thmInfo cv v) ∨ (∃ cv nP nF, c = .ctorInfo cv nP nF)) :
    ∃ cR ∈ (IxVM.Consistency.claimedEnv envR).consts, ConstCompat cR c := by
  have hcro_c := hcro
  obtain ⟨-, hnd, hsubT, -, hseeds, -⟩ := hcro_c
  rcases hprov.consts_ok c hc with hpin | ⟨tbl, rfl, -⟩ |
    ⟨a, a', ci₀, ha, hseed, hnm, hnotPinN, hreads, -, halign⟩
  · obtain ⟨kind, hk⟩ := hpin
    have hmR : c ∈ envR.consts := hsubT c (hshape.pins kind c hk)
    exact ⟨c, pinnedBasis_claimed ⟨kind, hk⟩ hmR, Or.inl rfl⟩
  · rcases hkind with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · obtain ⟨ciR, hfindR, -⟩ := hseeds a ha a' hseed
    obtain ⟨hmC, hna⟩ := IxVM.Consistency.seed_claimed hfindR
    have hnR : ciR.name = IxVM.Consistency.keyOf t a' := by simpa using List.find?_some hfindR
    rcases hkx.1 ciR hmC with ⟨tbl, rfl, -⟩ | ⟨kind, hk⟩ | ⟨a_R, ci₀_R, hreadsR, halR⟩
    · exact absurd rfl (hna tbl.structName .projTable)
    · exact absurd (hnR.trans hnm.symm) (hnotPinN kind ciR hk)
    · have ha_eq : a_R = a' := by
        have h1 : ciR.name = IxVM.Consistency.keyOf t a_R :=
          (alignCI_name halR).trans (readsIn_name_eq hreadsR)
        exact IxVM.Consistency.keyOf_inj (RoleTable.check_nodup ht).1 (h1.symm.trans hnR)
      subst a_R
      have hsame := IxVM.Consistency.ReadsIn.functional (RoleTable.check_nodup ht).1 hreadsR hreads
      refine ⟨ciR, hmC, ?_⟩
      -- None of `axiomInfo`, `defnInfo`, `thmInfo`, `ctorInfo` consults `env` in `alignCI`.
      cases hpl : binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' with
      | none => rw [hpl] at halR; simp [alignCI] at halR
      | some plan =>
        rw [hpl] at halR halign
        rcases hsame with rfl | ⟨cv, v, hb, hs, rfl, rfl⟩ | ⟨cv, caps1, caps2, rfl, rfl⟩
        · cases ci₀_R with
          | axiomInfo _ =>
            cases plan <;> simp only [alignCI] at halR halign
            all_goals first | cases halR | (rw [halR] at halign; exact Or.inl (Option.some.inj halign).symm)
          | defnInfo _ _ _ =>
            cases plan <;> simp only [alignCI] at halR halign
            all_goals first | cases halR | (rw [halR] at halign; exact Or.inl (Option.some.inj halign).symm)
          | thmInfo _ _ =>
            cases plan <;> simp only [alignCI] at halR halign
            all_goals first | cases halR | (rw [halR] at halign; exact Or.inl (Option.some.inj halign).symm)
          | ctorInfo _ _ _ =>
            cases plan <;> simp only [alignCI] at halR halign
            all_goals first | cases halR | (rw [halR] at halign; exact Or.inl (Option.some.inj halign).symm)
          | indInfo _ _ =>
            cases plan with
            | ind pTy imeta =>
              simp only [alignCI] at halign
              cases ha1 : alignExpr _ pTy _ with
              | none => rw [ha1] at halign; cases halign
              | some ty' =>
                rw [ha1] at halign; simp only [Option.some.injEq] at halign
                subst halign
                rcases hkind with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
            | _ => simp [alignCI] at halign
          | recInfo _ _ _ _ =>
            cases plan with
            | recr pTy pRules =>
              simp only [alignCI] at halign
              cases ha1 : alignExpr _ pTy _ with
              | none => rw [ha1] at halign; cases halign
              | some ty' =>
                rw [ha1] at halign; try dsimp only at halign
                cases hr1 : alignRecRules _ _ _ _ _ _ _ _ with
                | none => rw [hr1] at halign; cases halign
                | some rs' =>
                  rw [hr1] at halign; simp only [Option.some.injEq] at halign
                  subst halign
                  rcases hkind with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
            | _ => simp [alignCI] at halign
          | projInfo _ => simp [alignCI] at halign
        · cases plan with
          | defn pTy pVal =>
            simp only [alignCI] at halR halign
            cases ha1 : alignExpr cv.levelParams pTy cv.type with
            | none => rw [ha1] at halR; cases halR
            | some ty' =>
              rw [ha1] at halR halign; try dsimp only at halR halign
              cases hv1 : alignExpr cv.levelParams pVal v with
              | none => rw [hv1] at halR; cases halR
              | some val' =>
                rw [hv1] at halR halign
                simp only [Option.some.injEq] at halR halign
                subst halR halign
                exact Or.inr (Or.inl ⟨⟨cv.name, cv.levelParams, ty'⟩, val', hb, hs, rfl, rfl⟩)
          | _ => simp [alignCI] at halR
        · cases plan with
          | ind pTy imeta =>
            simp only [alignCI] at halign
            cases ha1 : alignExpr cv.levelParams pTy cv.type with
            | none => rw [ha1] at halign; cases halign
            | some ty' =>
              rw [ha1] at halign; simp only [Option.some.injEq] at halign
              subst halign
              rcases hkind with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
          | _ => simp [alignCI] at halign

/-- **Phase 2 of the aligned bridge (inductives)**: since every constructor is already matched
literally by Phase 1 (`aligned_nonDep_compat`), `alignIndCaps` receives identical constructor
lookups in `envR` and `small`, so every `.indInfo` of `small` is literally in `(claimedEnv envR).consts`. -/
theorem aligned_ind_mem {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    {cvT : ConstantVal .anon} {caps : IndCaps .anon}
    (hc : ConstantInfo.indInfo cvT caps ∈ small.consts) :
    ConstantInfo.indInfo cvT caps ∈ (IxVM.Consistency.claimedEnv envR).consts := by
  have hcro_c := hcro
  obtain ⟨-, hnd, hsubT, -, hseeds, -⟩ := hcro_c
  rcases hprov.consts_ok _ hc with hpin | ⟨_, h, -⟩ |
    ⟨a, a', ci₀, ha, hseed, hnm, hnotPinN, hreads, hctor, halign⟩
  · obtain ⟨kind, hk⟩ := hpin
    exact pinnedBasis_claimed ⟨kind, hk⟩ (hsubT _ (hshape.pins kind _ hk))
  · cases h
  · obtain ⟨ciR, hfindR, -⟩ := hseeds a ha a' hseed
    obtain ⟨hmC, hna⟩ := IxVM.Consistency.seed_claimed hfindR
    have hnR : ciR.name = IxVM.Consistency.keyOf t a' := by simpa using List.find?_some hfindR
    rcases hkx.1 ciR hmC with ⟨tbl, rfl, -⟩ | ⟨kind, hk⟩ | ⟨a_R, ci₀_R, hreadsR, halR⟩
    · exact absurd rfl (hna tbl.structName .projTable)
    · exact absurd (hnR.trans hnm.symm) (hnotPinN kind ciR hk)
    · have ha_eq : a_R = a' := by
        have h1 : ciR.name = IxVM.Consistency.keyOf t a_R :=
          (alignCI_name halR).trans (readsIn_name_eq hreadsR)
        exact IxVM.Consistency.keyOf_inj (RoleTable.check_nodup ht).1 (h1.symm.trans hnR)
      subst a_R
      have hsame := IxVM.Consistency.ReadsIn.functional (RoleTable.check_nodup ht).1 hreadsR hreads
      cases hpl : binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' with
      | none => rw [hpl] at halign; simp [alignCI] at halign
      | some plan =>
        rw [hpl] at halR halign
        have hctor_eq : ∀ pTy imeta ctorA nF,
            plan = .ind pTy imeta → imeta.singleCtor? = some (ctorA, nF) →
            (IxVM.Consistency.claimedEnv envR).find? (IxVM.Consistency.keyOf t ctorA) =
              small.find? (IxVM.Consistency.keyOf t ctorA) := by
          intro pTy imeta ctorA nF hpeq hsc
          obtain ⟨cvC, nP, hfS⟩ := hctor pTy imeta ctorA nF (by rw [hpl, hpeq]) hsc
          have hmS := List.mem_of_find?_eq_some hfS
          obtain ⟨cR, hmCR, hcompC⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
            (Or.inr (Or.inr (Or.inr ⟨cvC, nP, nF, rfl⟩)))
          obtain rfl := hcompC.eq_of_ctor
          have hnC : (ConstantInfo.ctorInfo cvC nP nF).name = IxVM.Consistency.keyOf t ctorA := by
            simpa using List.find?_some hfS
          rw [hfS, ← hnC]
          exact (claimedEnv_find?_of_mem hnd hmCR).1
        have hgo : ∀ (cv0 : ConstantVal .anon) (c1 c2 : IndCaps .anon),
            alignCI t (some plan) (IxVM.Consistency.claimedEnv envR) (.indInfo cv0 c1) = some ciR →
            alignCI t (some plan) small (.indInfo cv0 c2) = some (.indInfo cvT caps) →
            ciR = .indInfo cvT caps := by
          intro cv0 c1 c2 h1 h2
          cases plan with
          | ind pTy imeta =>
            simp only [alignCI] at h1 h2
            cases ha1 : alignExpr cv0.levelParams pTy cv0.type with
            | none => rw [ha1] at h1; cases h1
            | some ty' =>
              rw [ha1] at h1 h2
              simp only [Option.some.injEq] at h1 h2
              subst h1
              have hcaps : alignIndCaps t imeta (IxVM.Consistency.claimedEnv envR).find?
                  ⟨cv0.name, cv0.levelParams, ty'⟩ =
                  alignIndCaps t imeta small.find? ⟨cv0.name, cv0.levelParams, ty'⟩ := by
                unfold alignIndCaps
                cases hsc : imeta.singleCtor? with
                | none => rfl
                | some sc =>
                  obtain ⟨ctorA, nF⟩ := sc
                  dsimp only
                  rw [hctor_eq pTy imeta ctorA nF rfl hsc]
              rw [hcaps]
              exact h2
          | _ => simp [alignCI] at h1
        rcases hsame with rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨cv0, c1, c2, rfl, rfl⟩
        · cases ci₀_R with
          | indInfo cv0 c1 =>
            have heq := hgo cv0 c1 c1 halR halign
            rw [← heq]; exact hmC
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
            cases plan <;> simp only [alignCI] at halign
            all_goals first | cases halign | (
              cases ha1 : alignExpr _ _ _ with
              | none => rw [ha1] at halign; cases halign
              | some _ =>
                rw [ha1] at halign; try dsimp only at halign
                first
                  | (simp only [Option.some.injEq] at halign; cases halign)
                  | (cases ha2 : alignExpr _ _ _ with
                     | none => rw [ha2] at halign; cases halign
                     | some _ => rw [ha2] at halign; simp only [Option.some.injEq] at halign; cases halign)
                  | (cases hr2 : alignRecRules _ _ _ _ _ _ _ _ with
                     | none => rw [hr2] at halign; cases halign
                     | some _ => rw [hr2] at halign; simp only [Option.some.injEq] at halign; cases halign))
        · cases plan with
          | defn pTy pVal =>
            simp only [alignCI] at halign
            cases ha1 : alignExpr _ pTy _ with
            | none => rw [ha1] at halign; cases halign
            | some _ =>
              rw [ha1] at halign; try dsimp only at halign
              cases hv1 : alignExpr _ pVal _ with
              | none => rw [hv1] at halign; cases halign
              | some _ =>
                rw [hv1] at halign; simp only [Option.some.injEq] at halign
                cases halign
          | _ => simp [alignCI] at halign
        · have heq := hgo cv0 c1 c2 halR halign
          rw [← heq]; exact hmC

/-- **Phase 3 of the aligned bridge (recursors)**: since constructors (Phase 1) and inductives
(Phase 2) are literally matched in `claimedEnv envR`, `alignRecRules` (`sumRules`) produces
identical rule lists on `envR` and `small`, so every `.recInfo` of `small` is literally in
`(claimedEnv envR).consts`. -/
theorem aligned_rec_mem {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    (hclosed : ReadClosed small)
    {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}
    (hc : ConstantInfo.recInfo cvR mI rP rules ∈ small.consts) :
    ConstantInfo.recInfo cvR mI rP rules ∈ (IxVM.Consistency.claimedEnv envR).consts := by
  have hcro_c := hcro
  obtain ⟨-, hnd, hsubT, -, hseeds, -⟩ := hcro_c
  rcases hprov.consts_ok _ hc with hpin | ⟨_, h, -⟩ |
    ⟨a, a', ci₀, ha, hseed, hnm, hnotPinN, hreads, -, halign⟩
  · obtain ⟨kind, hk⟩ := hpin
    exact pinnedBasis_claimed ⟨kind, hk⟩ (hsubT _ (hshape.pins kind _ hk))
  · cases h
  · obtain ⟨ciR, hfindR, -⟩ := hseeds a ha a' hseed
    obtain ⟨hmC, hna⟩ := IxVM.Consistency.seed_claimed hfindR
    have hnR : ciR.name = IxVM.Consistency.keyOf t a' := by simpa using List.find?_some hfindR
    rcases hkx.1 ciR hmC with ⟨tbl, rfl, -⟩ | ⟨kind, hk⟩ | ⟨a_R, ci₀_R, hreadsR, halR⟩
    · exact absurd rfl (hna tbl.structName .projTable)
    · exact absurd (hnR.trans hnm.symm) (hnotPinN kind ciR hk)
    · have ha_eq : a_R = a' := by
        have h1 : ciR.name = IxVM.Consistency.keyOf t a_R :=
          (alignCI_name halR).trans (readsIn_name_eq hreadsR)
        exact IxVM.Consistency.keyOf_inj (RoleTable.check_nodup ht).1 (h1.symm.trans hnR)
      subst a_R
      have hsame := IxVM.Consistency.ReadsIn.functional (RoleTable.check_nodup ht).1 hreadsR hreads
      -- Notice `recRuleBits` only inspects `ctorInfo` and `indInfo` lookups, all already matched!
      let cEnv := IxVM.Consistency.claimedEnv envR
      have hfindRec : ∀ k (c_s : ConstantInfo .anon), small.find? k = some c_s →
          (∀ cv nP nF, c_s = .ctorInfo cv nP nF → cEnv.find? k = some c_s) ∧
          (∀ cv caps, c_s = .indInfo cv caps → cEnv.find? k = some c_s) ∧
          (∀ cv caps, (∀ cv' caps', c_s ≠ .indInfo cv' caps') →
            (∀ tbl, c_s ≠ .projInfo tbl) → cEnv.find? k ≠ some (.indInfo cv caps)) := by
        intro k c_s hs
        have hmS := List.mem_of_find?_eq_some hs
        have hnS : c_s.name = k := by simpa using List.find?_some hs
        refine ⟨?_, ?_, ?_⟩
        · intro cv nP nF hcs
          subst hcs
          obtain ⟨cR, hmCR, hcompC⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
            (Or.inr (Or.inr (Or.inr ⟨cv, nP, nF, rfl⟩)))
          obtain rfl := hcompC.eq_of_ctor
          rw [← hnS]
          exact (claimedEnv_find?_of_mem hnd hmCR).1
        · intro cv caps hcs
          subst hcs
          have hmCR := aligned_ind_mem ht hshape hcro hkx hprov hmS
          rw [← hnS]
          exact (claimedEnv_find?_of_mem hnd hmCR).1
        · intro cv caps hni hnp hfR
          cases c_s with
          | indInfo _ _ => exact hni _ _ rfl
          | projInfo _ => exact hnp _ rfl
          | axiomInfo cv0 =>
            obtain ⟨cR, hmCR, hcomp⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
              (Or.inl ⟨cv0, rfl⟩)
            have hf1 : cEnv.find? k = some cR := by
              rw [← hnS, hcomp.name_eq]; exact (claimedEnv_find?_of_mem hnd hmCR).1
            rw [hf1] at hfR; cases hfR
            rcases hcomp with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;> cases h1
          | defnInfo cv0 v0 h0 =>
            obtain ⟨cR, hmCR, hcomp⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
              (Or.inr (Or.inl ⟨cv0, v0, h0, rfl⟩))
            have hf1 : cEnv.find? k = some cR := by
              rw [← hnS, hcomp.name_eq]; exact (claimedEnv_find?_of_mem hnd hmCR).1
            rw [hf1] at hfR; cases hfR
            rcases hcomp with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;> cases h1
          | thmInfo cv0 v0 =>
            obtain ⟨cR, hmCR, hcomp⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
              (Or.inr (Or.inr (Or.inl ⟨cv0, v0, rfl⟩)))
            have hf1 : cEnv.find? k = some cR := by
              rw [← hnS, hcomp.name_eq]; exact (claimedEnv_find?_of_mem hnd hmCR).1
            rw [hf1] at hfR; cases hfR
            rcases hcomp with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;> cases h1
          | ctorInfo cv0 nP0 nF0 =>
            obtain ⟨cR, hmCR, hcomp⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmS
              (Or.inr (Or.inr (Or.inr ⟨cv0, nP0, nF0, rfl⟩)))
            have hf1 : cEnv.find? k = some cR := by
              rw [← hnS, hcomp.name_eq]; exact (claimedEnv_find?_of_mem hnd hmCR).1
            rw [hf1] at hfR; cases hfR
            rcases hcomp with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;> cases h1
          | recInfo cv0 mI0 rP0 rs0 =>
            rcases hprov.consts_ok _ hmS with ⟨kd, hkd⟩ | ⟨_, hbad, -⟩ |
              ⟨a0, a0', ci00, ha0, hsd0, hnm0, hnp0, hrd0, -, hal0⟩
            · have hf1 := (claimedEnv_find?_of_mem hnd
                (pinnedBasis_claimed ⟨kd, hkd⟩ (hsubT _ (hshape.pins kd _ hkd)))).1
              rw [hnS] at hf1
              rw [hf1] at hfR; cases hfR
            · cases hbad
            · obtain ⟨ciR0, hfR0, -⟩ := hseeds a0 ha0 a0' hsd0
              have hmC0 := (IxVM.Consistency.seed_claimed hfR0).1
              have hnR0 : ciR0.name = IxVM.Consistency.keyOf t a0' := by
                simpa using List.find?_some hfR0
              have hfC0 : cEnv.find? k = some ciR0 := by
                have := (claimedEnv_find?_of_mem hnd hmC0).1
                rw [hnR0, ← hnm0, hnS] at this
                exact this
              have hciR0 : ciR0 = .indInfo cv caps := Option.some.inj (hfC0.symm.trans hfR)
              rcases hkx.1 ciR0 hmC0 with ⟨tbl, hbad, -⟩ | ⟨kd, hkd⟩ | ⟨a_R0, ci0_R0, hrdR0, halR0⟩
              · rw [hciR0] at hbad; cases hbad
              · exact absurd (hnR0.trans hnm0.symm) (hnp0 kd ciR0 hkd)
              · have ha_eq0 : a_R0 = a0' := by
                  have h1 : ciR0.name = IxVM.Consistency.keyOf t a_R0 :=
                    (alignCI_name halR0).trans (readsIn_name_eq hrdR0)
                  exact IxVM.Consistency.keyOf_inj (RoleTable.check_nodup ht).1 (h1.symm.trans hnR0)
                subst a_R0
                rw [hciR0] at halR0
                have hsame0 := IxVM.Consistency.ReadsIn.functional (RoleTable.check_nodup ht).1
                  hrdR0 hrd0
                cases hpl0 : binderPlanAt (IxVM.Consistency.storeOver E₀ R) a0' with
                | none => rw [hpl0] at hal0; simp [alignCI] at hal0
                | some pl0 =>
                  rw [hpl0] at halR0 hal0
                  rcases hsame0 with rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
                  · cases ci0_R0 with
                    | indInfo _ _ =>
                      cases pl0 <;> simp only [alignCI] at hal0
                      all_goals first | cases hal0 | (
                        cases hx : alignExpr _ _ _ with
                        | none => rw [hx] at hal0; cases hal0
                        | some _ => rw [hx] at hal0; simp only [Option.some.injEq] at hal0; cases hal0)
                    | _ =>
                      cases pl0 <;> simp only [alignCI] at halR0
                      all_goals first | cases halR0 | (
                        cases hx : alignExpr _ _ _ with
                        | none => rw [hx] at halR0; cases halR0
                        | some _ =>
                          rw [hx] at halR0; try dsimp only at halR0
                          first
                            | (simp only [Option.some.injEq] at halR0; cases halR0)
                            | (cases hy : alignExpr _ _ _ with
                               | none => rw [hy] at halR0; cases halR0
                               | some _ => rw [hy] at halR0; simp only [Option.some.injEq] at halR0; cases halR0)
                            | (cases hz : alignRecRules _ _ _ _ _ _ _ _ with
                               | none => rw [hz] at halR0; cases halR0
                               | some _ => rw [hz] at halR0; simp only [Option.some.injEq] at halR0; cases halR0))
                  · cases pl0 <;> simp only [alignCI] at halR0
                    all_goals first | cases halR0 | (
                      cases hx : alignExpr _ _ _ with
                      | none => rw [hx] at halR0; cases halR0
                      | some _ =>
                        rw [hx] at halR0; try dsimp only at halR0
                        cases hy : alignExpr _ _ _ with
                        | none => rw [hy] at halR0; cases halR0
                        | some _ => rw [hy] at halR0; simp only [Option.some.injEq] at halR0; cases halR0)
                  · cases pl0 <;> simp only [alignCI] at hal0
                    all_goals first | cases hal0 | (
                      cases hx : alignExpr _ _ _ with
                      | none => rw [hx] at hal0; cases hal0
                      | some _ => rw [hx] at hal0; simp only [Option.some.injEq] at hal0; cases hal0)
      have hrules_eq : ∀ recName lps mI0 rP0 ty0 rls0 pRls rs1 rs2,
          alignRecRules cEnv.find? recName lps mI0 rP0 ty0 rls0 pRls = some rs1 →
          alignRecRules small.find? recName lps mI0 rP0 ty0 rls0 pRls = some rs2 →
          rs1 = rs2 := by
        intro recName lps mI0 rP0 ty0 rls0
        induction rls0 with
        | nil =>
          intro pRls rs1 rs2 h1 h2
          cases pRls with
          | nil => simp only [alignRecRules, Option.some.injEq] at h1 h2; exact h1.symm.trans h2
          | cons _ _ => simp [alignRecRules] at h1
        | cons rl rls ih =>
          intro pRls rs1 rs2 h1 h2
          cases pRls with
          | nil => simp [alignRecRules] at h1
          | cons p ps =>
            simp only [alignRecRules] at h1 h2
            cases ha1 : alignExpr lps p rl.rhs with
            | none => rw [ha1] at h1; cases h1
            | some rhs' =>
              rw [ha1] at h1 h2; try dsimp only at h1 h2
              cases hf2 : small.find? rl.ctor with
              | none => rw [hf2] at h2; cases h2
              | some cC =>
                rw [hf2] at h2
                cases cC with
                | ctorInfo cvC nP nF =>
                  have hf1 : cEnv.find? rl.ctor = some (.ctorInfo cvC nP nF) :=
                    (hfindRec rl.ctor _ hf2).1 cvC nP nF rfl
                  rw [hf1] at h1; simp only at h1 h2
                  cases hr1 : alignRecRules cEnv.find? recName lps mI0 rP0 ty0 rls ps with
                  | none => rw [hr1] at h1; cases h1
                  | some rest1 =>
                    cases hr2 : alignRecRules small.find? recName lps mI0 rP0 ty0 rls ps with
                    | none => rw [hr2] at h2; cases h2
                    | some rest2 =>
                      rw [hr1] at h1; rw [hr2] at h2
                      simp only [Option.some.injEq] at h1 h2
                      subst h1 h2
                      rw [ih ps rest1 rest2 hr1 hr2]
                      congr 1
                      simp only [recRuleBits, recRuleKOf, recRuleEtaOf, hf1, hf2]
                      cases hfn : (cvC.type.piResult).getAppFn with
                      | const T _ =>
                        have hrefC : RefsInL (KeysOf small) cvC.type :=
                          hclosed.2.1 _ (List.mem_of_find?_eq_some hf2)
                        have hKT : KeysOf small T := by
                          have h := refsInL_getAppFn (refsInL_piResult hrefC)
                          rw [hfn] at h; exact h
                        obtain ⟨ciT2, hT2⟩ := find?_isSome_of_keysOf hKT
                        simp only [hT2]
                        cases ciT2 with
                        | indInfo cvT caps =>
                          simp only [(hfindRec T _ hT2).2.1 cvT caps rfl]
                        | projInfo tbl =>
                          have hnmT : (ConstantInfo.projInfo tbl).name = T := by
                            simpa using List.find?_some hT2
                          cases hT1 : cEnv.find? T with
                          | none => rfl
                          | some ciT1 =>
                            cases ciT1 with
                            | indInfo cvT1 caps1 =>
                              exfalso
                              have hmT1 := List.mem_of_find?_eq_some hT1
                              have hnaT1 : IxVM.Consistency.isModelAux (.indInfo cvT1 caps1) = false := by
                                have := (List.mem_filter.mp hmT1).2
                                simpa using this
                              have hnT1 : cvT1.name = projTableName tbl.structName := by
                                have h1 : (ConstantInfo.indInfo cvT1 caps1).name = T := by
                                  simpa using List.find?_some hT1
                                exact h1.trans hnmT.symm
                              simp [IxVM.Consistency.isModelAux, ConstantInfo.name, ConstantInfo.toConstantVal,
                                hnT1, projTableName, auxKey] at hnaT1
                            | _ => rfl
                        | _ =>
                          cases hT1 : cEnv.find? T with
                          | none => rfl
                          | some ciT1 =>
                            cases ciT1 with
                            | indInfo cvT1 caps1 =>
                              exact absurd hT1 ((hfindRec T _ hT2).2.2 cvT1 caps1
                                (fun _ _ h => by cases h) (fun _ h => by cases h))
                            | _ => rfl
                      | _ => rfl
                | _ => cases h2
      cases hpl : binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' with
      | none => rw [hpl] at halign; simp [alignCI] at halign
      | some plan =>
        rw [hpl] at halR halign
        rcases hsame with rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
        · cases ci₀_R with
          | recInfo cv0 mI0 rP0 rls0 =>
            cases plan with
            | recr pTy pRls =>
              simp only [alignCI] at halR halign
              cases ha1 : alignExpr cv0.levelParams pTy cv0.type with
              | none => rw [ha1] at halR; cases halR
              | some ty' =>
                rw [ha1] at halR halign; try dsimp only at halR halign
                cases hr1 : alignRecRules cEnv.find? cv0.name cv0.levelParams mI0 rP0 ty' rls0 pRls with
                | none => rw [hr1] at halR; cases halR
                | some rs1 =>
                  cases hr2 : alignRecRules small.find? cv0.name cv0.levelParams mI0 rP0 ty' rls0 pRls with
                  | none => rw [hr2] at halign; cases halign
                  | some rs2 =>
                    rw [hr1] at halR; rw [hr2] at halign
                    simp only [Option.some.injEq] at halR halign
                    subst halR
                    rw [← halign, ← hrules_eq _ _ _ _ _ _ _ _ _ hr1 hr2]
                    exact hmC
            | _ => simp [alignCI] at halR
          | _ =>
            cases plan <;> simp only [alignCI] at halign
            all_goals first | cases halign | (
              cases hx : alignExpr _ _ _ with
              | none => rw [hx] at halign; cases halign
              | some _ =>
                rw [hx] at halign; try dsimp only at halign
                first
                  | (simp only [Option.some.injEq] at halign; cases halign)
                  | (cases hy : alignExpr _ _ _ with
                     | none => rw [hy] at halign; cases halign
                     | some _ => rw [hy] at halign; simp only [Option.some.injEq] at halign; cases halign))
        · cases plan <;> simp only [alignCI] at halign
          all_goals first | cases halign | (
            cases hx : alignExpr _ _ _ with
            | none => rw [hx] at halign; cases halign
            | some _ =>
              rw [hx] at halign; try dsimp only at halign
              cases hy : alignExpr _ _ _ with
              | none => rw [hy] at halign; cases halign
              | some _ => rw [hy] at halign; simp only [Option.some.injEq] at halign; cases halign)
        · cases plan <;> simp only [alignCI] at halign
          all_goals first | cases halign | (
            cases hx : alignExpr _ _ _ with
            | none => rw [hx] at halign; cases halign
            | some _ => rw [hx] at halign; simp only [Option.some.injEq] at halign; cases halign)

/-- **Phase 4 of the aligned bridge (projection tables)**: every `.projInfo tbl` of `small` has a
`ConstCompat` projection table in `claimedEnv envR` (via `HasAlignedTables` from `KeptExactX`). -/
theorem aligned_proj_compat {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    {tbl : ProjTable .anon}
    (hc : ConstantInfo.projInfo tbl ∈ small.consts) :
    ∃ tbl_b, ConstantInfo.projInfo tbl_b ∈ (IxVM.Consistency.claimedEnv envR).consts ∧
      ConstCompat (.projInfo tbl_b) (.projInfo tbl) := by
  have hcro_c := hcro
  obtain ⟨-, hnd, -, -, -, -⟩ := hcro_c
  rcases hprov.consts_ok _ hc with hpin |
    ⟨tbl', htbl, cvT, capsT, cvC, bs, hT_s, hnb, hct, hnP, hnF, hC_s, hal, hstrip⟩ |
    ⟨_, _, _, _, _, hnm, _, _, _, _⟩
  · exact absurd rfl (pinnedBasis_name_not_aux hpin tbl.structName .projTable)
  · cases htbl
    have hmT_s := List.mem_of_find?_eq_some hT_s
    have hnT_s : cvT.name = tbl.structName := by
      simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hT_s
    have hmT_b := aligned_ind_mem ht hshape hcro hkx hprov hmT_s
    have hT_b : (IxVM.Consistency.claimedEnv envR).find? tbl.structName =
        some (.indInfo cvT capsT) := by
      rw [← hnT_s]; exact (claimedEnv_find?_of_mem hnd hmT_b).1
    have hmC_s := List.mem_of_find?_eq_some hC_s
    have hnC_s : cvC.name = tbl.ctor := by
      simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hC_s
    obtain ⟨cR, hmCR, hcompC⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmC_s
      (Or.inr (Or.inr (Or.inr ⟨cvC, tbl.numParams, tbl.numFields, rfl⟩)))
    obtain rfl := hcompC.eq_of_ctor
    have hC_b : (IxVM.Consistency.claimedEnv envR).find? tbl.ctor =
        some (.ctorInfo cvC tbl.numParams tbl.numFields) := by
      rw [← hnC_s]; exact (claimedEnv_find?_of_mem hnd hmCR).1
    have hbodies : ∃ bodies,
        structProjBodies tbl.structName tbl.numParams tbl.numFields cvC.type = some bodies ∧
        bodies.size = tbl.numFields := by
      unfold alignedTableOf at hal
      rw [hstrip] at hal
      simp only at hal
      cases hbd : structProjBodies cvT.name tbl.numParams tbl.numFields cvC.type with
      | none => rw [hbd] at hal; cases hal
      | some bodies =>
        rw [hbd] at hal
        dsimp only at hal
        split at hal
        · rename_i hsz
          rw [hnT_s] at hbd
          exact ⟨bodies, hbd, hsz⟩
        · cases hal
    obtain ⟨bodies, hbd, hsz⟩ := hbodies
    have hC_b' : (IxVM.Consistency.claimedEnv envR).find? tbl.ctor =
        some (.ctorInfo cvC capsT.etaParams capsT.etaFields) := by
      rw [hnP, hnF]; exact hC_b
    obtain ⟨tbl_b, hf_b, hAT⟩ := hkx.2 tbl.structName tbl.ctor cvT capsT cvC bs tbl.structSort bodies
      hT_b hnb hct hC_b' (by rw [hnP]; exact hstrip) (by rw [hnP, hnF]; exact hbd) (by rw [hnF]; exact hsz)
    have hsn : tbl.structName = tbl_b.structName := by
      have hn := List.find?_some hf_b
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey,
        beq_iff_eq, Key.aux.injEq] at hn
      exact hn.1.symm
    have hcomp := constCompat_of_alignedTable hAT hsn hT_b hC_b hct hnP hnF hal hstrip
    exact ⟨tbl_b, List.mem_of_find?_eq_some hf_b, hcomp⟩
  · -- A `.projInfo` name is `.aux _ .projTable`, never `keyOf t a'`.
    have : False := by
      unfold IxVM.Consistency.keyOf at hnm
      split at hnm <;>
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey] at hnm
    exact this.elim

/-- **Full compatibility of `small` with `claimedEnv envR`**: combining Phases 1–4, every constant
of `small` has a `ConstCompat` match in `claimedEnv envR` (literal equality except possibly
definition hints and strengthened projection-table guards), and every `T ∈ KeysOf small` satisfies
`ProjCompat (claimedEnv envR) small T i`. -/
theorem aligned_all_compat {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    (hclosed : ReadClosed small) :
    (∀ c ∈ small.consts, ∃ cR ∈ (IxVM.Consistency.claimedEnv envR).consts, ConstCompat cR c) ∧
    (∀ T i, KeysOf small T → ProjCompat (IxVM.Consistency.claimedEnv envR) small T i) := by
  have hsub : ∀ c ∈ small.consts,
      ∃ cR ∈ (IxVM.Consistency.claimedEnv envR).consts, ConstCompat cR c := by
    intro c hc
    cases c with
    | axiomInfo cv =>
      exact aligned_nonDep_compat ht hshape hcro hkx hprov hc (Or.inl ⟨cv, rfl⟩)
    | defnInfo cv v h =>
      exact aligned_nonDep_compat ht hshape hcro hkx hprov hc (Or.inr (Or.inl ⟨cv, v, h, rfl⟩))
    | thmInfo cv v =>
      exact aligned_nonDep_compat ht hshape hcro hkx hprov hc (Or.inr (Or.inr (Or.inl ⟨cv, v, rfl⟩)))
    | ctorInfo cv nP nF =>
      exact aligned_nonDep_compat ht hshape hcro hkx hprov hc (Or.inr (Or.inr (Or.inr ⟨cv, nP, nF, rfl⟩)))
    | indInfo cv caps =>
      exact ⟨.indInfo cv caps, aligned_ind_mem ht hshape hcro hkx hprov hc, Or.inl rfl⟩
    | recInfo cv mI rP rs =>
      exact ⟨.recInfo cv mI rP rs, aligned_rec_mem ht hshape hcro hkx hprov hclosed hc, Or.inl rfl⟩
    | projInfo tbl =>
      obtain ⟨tbl_b, hm_b, hcomp⟩ := aligned_proj_compat ht hshape hcro hkx hprov hc
      exact ⟨.projInfo tbl_b, hm_b, hcomp⟩
  refine ⟨hsub, ?_⟩
  have hcro_c := hcro
  obtain ⟨-, hnd, -, -, -, -⟩ := hcro_c
  have hndC := claimedEnv_nodup hnd
  intro T i hKT
  unfold ProjCompat Env.findProj?
  cases hps : small.find? (projTableName T) with
  | some ci_s =>
    have hm_s := List.mem_of_find?_eq_some hps
    have hn_s : ci_s.name = projTableName T := by simpa using List.find?_some hps
    obtain ⟨ci_b, hm_b, hcomp⟩ := hsub ci_s hm_s
    have hpb : (IxVM.Consistency.claimedEnv envR).find? (projTableName T) = some ci_b := by
      rw [← hn_s, hcomp.name_eq]; exact (claimedEnv_find?_of_mem hnd hm_b).1
    rw [hpb]
    cases ci_s with
    | projInfo tbl_s =>
      rcases hcomp with rfl | ⟨_, _, _, _, _, hbad⟩ |
        ⟨tbl_b, tbl_s', h1, h2, hsn, hlps, hnP, hct, hnF, hbd, hss, hoff, hgd⟩
      · by_cases hi : i < tbl_s.numFields
        · simp only [hi, ↓reduceIte]
          exact Or.inr ⟨tbl_s.entry i, tbl_s.entry i, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, fun _ _ h => h⟩
        · simp [hi]
      · cases hbad
      · cases h1; cases h2
        by_cases hi : i < tbl_s.numFields
        · have hib : i < tbl_b.numFields := by rw [← hnF]; exact hi
          simp only [hi, hib, ↓reduceIte]
          refine Or.inr ⟨tbl_b.entry i, tbl_s.entry i, rfl, rfl, hsn, rfl, hlps, hnP, hct, hnF, ?_, hss, hoff, ?_⟩
          · simp only [ProjTable.entry, hbd]
          · intro φ hss0 hgd_s
            exact hgd i hi φ (by simpa [ProjTable.entry, hss] using hss0) hgd_s
        · have hib : ¬ i < tbl_b.numFields := by rw [← hnF]; exact hi
          simp [hi, hib]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
      exfalso
      rcases hprov.consts_ok _ hm_s with hpin | ⟨_, hbad, -⟩ | ⟨_, _, _, _, _, hnm, -, -, -, -⟩
      · exact pinnedBasis_name_not_aux hpin T .projTable hn_s
      · cases hbad
      · rw [hn_s] at hnm
        unfold IxVM.Consistency.keyOf at hnm
        split at hnm <;> simp [projTableName, auxKey] at hnm
  | none =>
    cases hpb : (IxVM.Consistency.claimedEnv envR).find? (projTableName T) with
    | none => simp
    | some ci_b =>
      cases ci_b with
      | projInfo tbl_b =>
        exfalso
        have hm_b := List.mem_of_find?_eq_some hpb
        have hn_b : tbl_b.structName = T := by
          have hn := List.find?_some hpb
          simp only [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey,
            beq_iff_eq, Key.aux.injEq] at hn
          exact hn.1
        rcases hkx.1 _ hm_b with ⟨tbl_b', htb, hAT⟩ | hpin | ⟨_, _, hreadsR, halR⟩
        · cases htb
          obtain ⟨cvTb, capsTb, cvCb, bsb, hTb, hnb, hctb, hnPb, hnFb, hCb, -, hstripb, hbodsb, hszb, -⟩ := hAT
          rw [hn_b] at hTb hnb hbodsb
          obtain ⟨ciT_s, hT_s⟩ := find?_isSome_of_keysOf hKT
          have hmT_s := List.mem_of_find?_eq_some hT_s
          have hnT_s : ciT_s.name = T := by simpa using List.find?_some hT_s
          obtain ⟨cR_T, hmCR_T, hcompT⟩ := hsub ciT_s hmT_s
          have hfT_b : (IxVM.Consistency.claimedEnv envR).find? T = some cR_T := by
            rw [← hnT_s, hcompT.name_eq]; exact (claimedEnv_find?_of_mem hnd hmCR_T).1
          rw [hfT_b] at hTb; cases hTb
          cases ciT_s with
          | indInfo cvTs capsTs =>
            rcases hcompT with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
            · cases h1
              have hC_s : small.find? tbl_b.ctor =
                  some (.ctorInfo cvCb capsTb.etaParams capsTb.etaFields) := by
                rcases hprov.consts_ok _ hmT_s with hpinT | ⟨_, hbad, -⟩ |
                  ⟨a, a', ci₀, ha, hseed, hnm, hnp, hreads, hctor, halign⟩
                · exfalso
                  have hres := pinnedBasis_ind_reserved hpinT
                  have hnT_s' : cvTb.name = T := by
                    simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hnT_s
                  rw [hnT_s', hnb] at hres
                  cases hres
                · cases hbad
                · cases hpl : binderPlanAt (IxVM.Consistency.storeOver E₀ R) a' with
                  | none => rw [hpl] at halign; simp [alignCI] at halign
                  | some plan =>
                    rw [hpl] at halign
                    cases ci₀ with
                    | indInfo cv0 caps0 =>
                      cases plan with
                      | ind pTy imeta =>
                        simp only [alignCI] at halign
                        cases hx : alignExpr cv0.levelParams pTy cv0.type with
                        | none => rw [hx] at halign; cases halign
                        | some ty' =>
                          rw [hx] at halign
                          simp only [Option.some.injEq] at halign
                          obtain ⟨hcv_eq, hcaps_eq⟩ := ConstantInfo.indInfo.inj halign
                          rw [← hcaps_eq] at hctb
                          unfold alignIndCaps at hctb
                          cases hsc : imeta.singleCtor? with
                          | none =>
                            rw [hsc] at hctb
                            cases hctb
                          | some sc =>
                            obtain ⟨ctorA, nF⟩ := sc
                            rw [hsc] at hctb
                            simp only [Option.some.injEq] at hctb
                            obtain ⟨cvC', nP', hfC'⟩ := hctor pTy imeta ctorA nF hpl hsc
                            rw [hctb] at hfC'
                            have hmC' := List.mem_of_find?_eq_some hfC'
                            obtain ⟨cR_C, hmCR_C, hcompC'⟩ := aligned_nonDep_compat ht hshape hcro hkx hprov hmC'
                              (Or.inr (Or.inr (Or.inr ⟨cvC', nP', nF, rfl⟩)))
                            obtain rfl := hcompC'.eq_of_ctor
                            have hnC' : cvC'.name = tbl_b.ctor := by
                              simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfC'
                            have hCb' : (IxVM.Consistency.claimedEnv envR).find? tbl_b.ctor =
                                some (.ctorInfo cvC' nP' nF) := by
                              rw [← hnC']; exact (claimedEnv_find?_of_mem hnd hmCR_C).1
                            rw [hCb'] at hCb
                            cases hCb
                            rw [hnPb, hnFb]
                            exact hfC'
                      | _ => simp [alignCI] at halign
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
                      cases plan <;> simp only [alignCI] at halign
                      all_goals first | cases halign | (
                        cases hx : alignExpr _ _ _ with
                        | none => rw [hx] at halign; cases halign
                        | some _ =>
                          rw [hx] at halign; try dsimp only at halign
                          first
                            | (simp only [Option.some.injEq] at halign; cases halign)
                            | (cases hy : alignExpr _ _ _ with
                               | none => rw [hy] at halign; cases halign
                               | some _ => rw [hy] at halign; simp only [Option.some.injEq] at halign; cases halign)
                            | (cases hz : alignRecRules _ _ _ _ _ _ _ _ with
                               | none => rw [hz] at halign; cases halign
                               | some _ => rw [hz] at halign; simp only [Option.some.injEq] at halign; cases halign))
              obtain ⟨tbl_s, hps'⟩ := hprov.tables_complete T tbl_b.ctor cvTb capsTb cvCb bsb
                tbl_b.structSort tbl_b.bodies hT_s hnb hctb hC_s
                (by rw [hnPb]; exact hstripb) (by rw [hnPb, hnFb]; exact hbodsb)
                (by rw [hnFb]; exact hszb)
              rw [hps] at hps'; cases hps'
            · cases h1
            · cases h1
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
            rcases hcompT with h1 | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;> cases h1
        · exact pinnedBasis_name_not_aux hpin tbl_b.structName .projTable rfl
        · have hnm := (alignCI_name halR).trans (readsIn_name_eq hreadsR)
          unfold IxVM.Consistency.keyOf at hnm
          split at hnm <;>
            simp [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey] at hnm
      | _ => simp

/-! ## Bridge V3 headline theorems (`aligned_bridge_of_keptExact`) -/

/-- **Bridge V3 (IxCC side, `aligned_bridge_of_keptExact`)**: given IxVM's consistency witness
`ConsistentReadOverAt` strengthened by `KeptExactX`, a valid admitted role table `t` with
`TableShape`, and a closed aligned environment `small` with `AlignedProvenance` over the loaded
records in native-only scope, **`small` has a model in every set theory (`HasModel.{u} small`)**. -/
theorem aligned_bridge_of_keptExact {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    (hclosed : ReadClosed small) :
    IxCC.Correct.HasModel.{u} small := by
  obtain ⟨hsub, hproj⟩ := aligned_all_compat ht hshape hcro hkx hprov hclosed
  have hndC := claimedEnv_nodup hcro.2.1
  have hM := hcro.2.2.2.2.2
  exact hasModel_of_compat hndC hsub hproj hclosed hM

/-- **Bridge V3 specialized to `readAligned`**: whenever `readAligned env limits = .ok r`, closure
(`ReadClosed r.kenv`) holds unconditionally by `readAligned_closed`, so `AlignedProvenance` plus
`ConsistentReadOverAt` and `KeptExactX` immediately gives `HasModel.{u} r.kenv`. -/
theorem aligned_bridge_of_keptExact_readAligned {env : IxCC.Ixon.V3.Env} {limits : Admission.Limits}
    {r : IxCC.Correct.EnvReading} {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR : Env .anon}
    (hread : readAligned env limits = .ok r)
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ r.kenv) :
    IxCC.Correct.HasModel.{u} r.kenv :=
  aligned_bridge_of_keptExact ht hshape hcro hkx hprov (readAligned_closed hread)

/-- **Collision-guarded Bridge V3 wrapper**: under `ViewHolds`, `ConsistentReadOverWith KeptExactX`,
`TableShape`, and `AlignedProvenance` (from Phase 1's record agreement on collision-free runs),
either the runs hashed a BLAKE3 collision with the view or `r.kenv` has a model in every set
theory. -/
theorem aligned_bridge_of_keptExact_view {env : IxCC.Ixon.V3.Env} {limits : Admission.Limits}
    {r : IxCC.Correct.EnvReading} {V : IxVM.Refinement.View} {callsA callsB : Calls}
    {t : RoleTable} {R : _root_.Ixon.Env} {envT : Env .anon} {seeds : List _root_.Address}
    (hread : readAligned env limits = .ok r)
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcroW : ConsistentReadOverWith.{u} KeptExactX callsA t R envT seeds)
    (hprov_of_noCol : ∀ E₀ envR, ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR →
      KeptExactX callsA t R envT seeds E₀ envR →
      ¬ V.HashedCollision [] (callsA ++ callsB) →
      AlignedProvenance t R seeds E₀ r.kenv) :
    V.HashedCollision [] (callsA ++ callsB) ∨ IxCC.Correct.HasModel.{u} r.kenv := by
  by_cases hcol : V.HashedCollision [] (callsA ++ callsB)
  · exact Or.inl hcol
  · obtain ⟨E₀, envR, hcro, hkx⟩ := hcroW
    exact Or.inr (aligned_bridge_of_keptExact_readAligned hread ht hshape hcro hkx
      (hprov_of_noCol E₀ envR hcro hkx hcol))

/-- **Exact lookup equality for aligned constants**: for every constant `c` found in `small` at
key `n`, `claimedEnv envR` returns `some c` literally for axioms, theorems, inductives,
constructors, and recursors (and the same `(cv, v)` up to reducibility hint for definitions). -/
theorem aligned_seed_lookup_eq {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    (hclosed : ReadClosed small)
    {n : Key .anon} {c : ConstantInfo .anon} (hf : small.find? n = some c) :
    ((∀ cv v h, c ≠ .defnInfo cv v h) → (∀ tbl, c ≠ .projInfo tbl) →
      (IxVM.Consistency.claimedEnv envR).find? n = small.find? n) ∧
    (∀ cv v h, c = .defnInfo cv v h →
      ∃ h', (IxVM.Consistency.claimedEnv envR).find? n = some (.defnInfo cv v h')) := by
  obtain ⟨hsub, -⟩ := aligned_all_compat ht hshape hcro hkx hprov hclosed
  have hndC := claimedEnv_nodup hcro.2.1
  obtain ⟨cR, hfR, hcomp⟩ := findCompat_of_sub hndC hsub n c hf
  refine ⟨fun hnd hnp => ?_, fun cv v h hc => ?_⟩
  · rcases hcomp with rfl | ⟨cv, v, _, h_s, rfl, rfl⟩ | ⟨_, tbl_s, rfl, rfl, -⟩
    · rw [hfR, hf]
    · exact absurd rfl (hnd cv v h_s)
    · exact absurd rfl (hnp tbl_s)
  · subst hc
    rcases hcomp with h1 | ⟨cv', v', h_b, _, rfl, h2⟩ | ⟨_, _, _, h2, _⟩
    · subst h1; exact ⟨h, hfR⟩
    · cases h2; exact ⟨h_b, hfR⟩
    · cases h2

/-- **Literal `Restricts` when definition hints and projection guards match**: combines
`aligned_all_compat` and `readAligned_closed` into `Restricts (claimedEnv envR) small`. -/
theorem aligned_restricts_of_exact {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR small : Env .anon}
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ small)
    (hclosed : ReadClosed small)
    (hDefEq : ∀ cv v h_s h_b,
      ConstantInfo.defnInfo cv v h_s ∈ small.consts →
      ConstantInfo.defnInfo cv v h_b ∈ (IxVM.Consistency.claimedEnv envR).consts →
      h_s = h_b)
    (hGuardEq : ∀ tbl_s tbl_b,
      ConstantInfo.projInfo tbl_s ∈ small.consts →
      ConstantInfo.projInfo tbl_b ∈ (IxVM.Consistency.claimedEnv envR).consts →
      tbl_s.structName = tbl_b.structName →
      tbl_s.guards = tbl_b.guards) :
    Restricts (IxVM.Consistency.claimedEnv envR) small := by
  obtain ⟨hsub, hproj⟩ := aligned_all_compat ht hshape hcro hkx hprov hclosed
  have hndC := claimedEnv_nodup hcro.2.1
  have hmem : ∀ c ∈ small.consts, c ∈ (IxVM.Consistency.claimedEnv envR).consts := by
    intro c hc
    obtain ⟨cR, hmR, hcomp⟩ := hsub c hc
    rcases hcomp with rfl | ⟨cv, v, hb, hs, rfl, rfl⟩ |
      ⟨tb, ts, rfl, rfl, hsn, hlps, hnP, hct, hnF, hbd, hss, hoff, -⟩
    · exact hmR
    · rw [hDefEq cv v hs hb hc hmR]; exact hmR
    · have hgd := hGuardEq ts tb hc hmR hsn
      cases tb; cases ts
      simp only at hsn hlps hnP hct hnF hbd hss hoff hgd
      subst hsn hlps hnP hct hnF hbd hss hoff hgd
      exact hmR
  have hfind : ∀ n, KeysOf small n →
      small.find? n = (IxVM.Consistency.claimedEnv envR).find? n := by
    rintro n ⟨c, hc, rfl⟩
    cases hs : small.find? c.name with
    | none =>
      unfold Env.find? at hs
      have := List.find?_eq_none.mp hs c hc
      simp at this
    | some c_s =>
      have hms := List.mem_of_find?_eq_some hs
      have hns : c_s.name = c.name := by simpa using List.find?_some hs
      have hmR := hmem c_s hms
      have hfR := (claimedEnv_find?_of_mem hcro.2.1 hmR).1
      rw [hns] at hfR
      exact hfR.symm
  have hprojEq : ∀ T i, KeysOf small T →
      small.findProj? T i = (IxVM.Consistency.claimedEnv envR).findProj? T i := by
    intro T i hKT
    rcases hproj T i hKT with ⟨hs, hb⟩ | ⟨eb, es, hfb, hfs, -⟩
    · rw [hs, hb]
    · obtain ⟨tbl_s, hf_s, hi_s, rfl⟩ := Env.findProj?_some hfs
      obtain ⟨tbl_b, hf_b, hi_b, rfl⟩ := Env.findProj?_some hfb
      have hms := List.mem_of_find?_eq_some hf_s
      have hmR := hmem _ hms
      have hns : (ConstantInfo.projInfo tbl_s).name = projTableName T := by
        simpa using List.find?_some hf_s
      have hfR := (claimedEnv_find?_of_mem hcro.2.1 hmR).1
      rw [hns, hf_b] at hfR
      cases hfR
      rw [hfs, hfb]
  exact ⟨KeysOf small, hfind, hprojEq, hclosed.1, hmem,
    fun c hc => ⟨c, hc, rfl⟩,
    hclosed.2.1, hclosed.2.2.1, hclosed.2.2.2.1,
    hclosed.2.2.2.2.1, hclosed.2.2.2.2.2.1, hclosed.2.2.2.2.2.2.1,
    hclosed.2.2.2.2.2.2.2.1, hclosed.2.2.2.2.2.2.2.2⟩

/-- **Bridge V3 directly via `restrictLit` (`hasModel_of_restricts`)**: when definition hints and
projection-table guards literally agree, `aligned_restricts_of_exact` produces `Restricts` and
`hasModel_of_restricts` (`restrictLit`) yields `HasModel.{u} r.kenv`. -/
theorem aligned_bridge_via_restrictLit {env : IxCC.Ixon.V3.Env} {limits : Admission.Limits}
    {r : IxCC.Correct.EnvReading} {callsA : Calls} {t : RoleTable} {R : _root_.Ixon.Env}
    {envT : Env .anon} {seeds : List _root_.Address} {E₀ : _root_.Ixon.Env} {envR : Env .anon}
    (hread : readAligned env limits = .ok r)
    (ht : t.check = .ok ())
    (hshape : IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT)
    (hcro : ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR)
    (hkx : KeptExactX callsA t R envT seeds E₀ envR)
    (hprov : AlignedProvenance t R seeds E₀ r.kenv)
    (hDefEq : ∀ cv v h_s h_b,
      ConstantInfo.defnInfo cv v h_s ∈ r.kenv.consts →
      ConstantInfo.defnInfo cv v h_b ∈ (IxVM.Consistency.claimedEnv envR).consts →
      h_s = h_b)
    (hGuardEq : ∀ tbl_s tbl_b,
      ConstantInfo.projInfo tbl_s ∈ r.kenv.consts →
      ConstantInfo.projInfo tbl_b ∈ (IxVM.Consistency.claimedEnv envR).consts →
      tbl_s.structName = tbl_b.structName →
      tbl_s.guards = tbl_b.guards) :
    IxCC.Correct.HasModel.{u} r.kenv :=
  hasModel_of_restricts
    (aligned_restricts_of_exact ht hshape hcro hkx hprov (readAligned_closed hread) hDefEq hGuardEq)
    hcro.2.2.2.2.2

/-! ## Bridge V3 Lemma B (`AdmitsAligned` from `CircuitComposedWith KeptExactX`) -/

/-- **Bridge V3 `Admits` over the aligned reading**: identical to `IxCC.Correct.Admits`, with
`readAligned` in place of `readEnv`. -/
def AdmitsAligned.{v} (claim : IxCC.Correct.Claim) (envBytes : ByteArray) (r : EnvReading) : Prop :=
  ∃ env, IxCC.Ixon.V3.decodeAnonymousEnv envBytes = .ok env ∧
    env.root = claim.env ∧
    env.bindingAddress = some claim.roleTable ∧
    readAligned env claim.kernelLimits = .ok r ∧
    HasModel.{v} r.kenv ∧
    r.keyAt claim.target ≠ none

/-- **Bridge V3 bridge obligation (`IxVMReadsAligned`)**: `IxVMReadsIxCC` restated over
`readAligned` in place of `readEnv`. -/
def IxVMReadsAligned.{v} (X : WitnessProp) : Prop :=
  ∀ (claim : IxCC.Correct.Claim) (envBytes : ByteArray) (env : IxCC.Ixon.V3.Env) (r : EnvReading)
    (V : IxVM.Refinement.View) (callsA callsB : Calls) (tb : ByteArray) (a : _root_.Address)
    (t : Ix.Kernel.RoleTable) (R : _root_.Ixon.Env) (envT : Ix.Kernel.Env .anon)
    (seeds : List _root_.Address),
    IxCC.Ixon.V3.decodeAnonymousEnv envBytes = .ok env → env.root = claim.env →
    env.bindingAddress = some claim.roleTable → readAligned env claim.kernelLimits = .ok r →
    IxCC.Src.KernelFront.kaddr claim.roleTable = a → SeedsAre env seeds → ViewHolds V env →
    IxVM.Refinement.Hashed callsB tb →
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash { address := a, bytes := tb } =
      .ok t →
    IxVM.Consistency.AllBound t → IxVM.Consistency.LoadedBy callsB R →
    IxVM.Consistency.TableShape.{v} t (fun _ => True) R envT →
    ConsistentReadOverWith.{v} X callsA t R envT seeds →
    V.HashedCollision [] (callsA ++ callsB) ∨ HasModel.{v} r.kenv

/-- **`IxVMReadsAligned KeptExactX` reduced to `AlignedProvenance` on collision-free runs**:
discharges `t.check = .ok ()` from `admitBinding` and applies `aligned_bridge_of_keptExact_view`. -/
theorem ixvmReadsAligned_of_provenance
    (hprov : ∀ (claim : IxCC.Correct.Claim) (envBytes : ByteArray) (env : IxCC.Ixon.V3.Env)
      (r : EnvReading) (V : IxVM.Refinement.View) (callsA callsB : Calls) (tb : ByteArray)
      (a : _root_.Address) (t : Ix.Kernel.RoleTable) (R : _root_.Ixon.Env)
      (envT : Ix.Kernel.Env .anon) (seeds : List _root_.Address)
      (E₀ : _root_.Ixon.Env) (envR : Ix.Kernel.Env .anon),
      IxCC.Ixon.V3.decodeAnonymousEnv envBytes = .ok env → env.root = claim.env →
      env.bindingAddress = some claim.roleTable → readAligned env claim.kernelLimits = .ok r →
      IxCC.Src.KernelFront.kaddr claim.roleTable = a → SeedsAre env seeds → ViewHolds V env →
      IxVM.Refinement.Hashed callsB tb →
      Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash { address := a, bytes := tb } =
        .ok t →
      IxVM.Consistency.AllBound t → IxVM.Consistency.LoadedBy callsB R →
      IxVM.Consistency.TableShape.{u} t (fun _ => True) R envT →
      ConsistentReadOverAt.{u} callsA t R envT seeds E₀ envR →
      KeptExactX callsA t R envT seeds E₀ envR →
      ¬ V.HashedCollision [] (callsA ++ callsB) →
      AlignedProvenance t R seeds E₀ r.kenv) :
    IxVMReadsAligned.{u} KeptExactX := by
  intro claim envBytes env r V callsA callsB tb a t R envT seeds hdec hroot hbind hread
    htable hsd hV hh hadm hall hload hshape hcroW
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ _).mp hadm).wellFormed
  exact aligned_bridge_of_keptExact_view hread ht hshape hcroW fun E₀ envR hcro hkx hno =>
    hprov claim envBytes env r V callsA callsB tb a t R envT seeds E₀ envR
      hdec hroot hbind hread htable hsd hV hh hadm hall hload hshape hcro hkx hno

/-- **Bridge V3 Lemma B (`admitsAligned_of_ixvm`)**: IxVM's certificate strengthened by `X`
(`CircuitComposedWith X`, targeting `X = KeptExactX`) and `IxVMReadsAligned X` give
`AdmitsAligned` or a BLAKE3 collision with the view. -/
theorem admitsAligned_of_ixvm {X : WitnessProp} (hC : CircuitComposedWith.{u} X)
    (hBr : IxVMReadsAligned.{u} X)
    {dA dB : IxVM.Refinement.Digest} (hA : IxVMAccepts dA) (hB : IxVMAccepts dB)
    {bytesB : ByteArray} {spec a : _root_.Address}
    (hbB : Ix.Claim.de bytesB = .ok (Ix.Claim.binding spec a))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim} (hbA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hscope : IxVM.Consistency.InScopeTyping cA) {ctx : Ix.ClaimContext}
    (hctx : cA.context? = some ctx) (hab : ctx.binding = a)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address}
    (hseeds : IxVM.Consistency.ClaimSeeds cA V seeds)
    {claim : IxCC.Correct.Claim} {envBytes : ByteArray} {env : IxCC.Ixon.V3.Env} {r : EnvReading}
    (hdec : IxCC.Ixon.V3.decodeAnonymousEnv envBytes = .ok env) (hroot : env.root = claim.env)
    (hbind : env.bindingAddress = some claim.roleTable)
    (hread : readAligned env claim.kernelLimits = .ok r) (hkey : r.keyAt claim.target ≠ none)
    (htable : IxCC.Src.KernelFront.kaddr claim.roleTable = a) (hsd : SeedsAre env seeds)
    (hV : ViewHolds V env) :
    (∃ callsA callsB : Calls,
        V.HashedCollision (bytesA :: bytesB :: IxVM.Consistency.committedFootprint)
          (callsA ++ callsB)) ∨
      AdmitsAligned.{u} claim envBytes r := by
  obtain ⟨callsB, hB'⟩ := hB _ hC
  obtain ⟨callsA, hspec⟩ := hA _ hB'
  rcases hspec bytesB spec a hbB hdB bytesA cA hbA hdA hscope ctx hctx hab V seeds hseeds with
    hcol | ⟨tb, t, R, envT, hh, hadm, hall, hload, hshape, hcro⟩
  · exact .inl ⟨callsA, callsB, hcol⟩
  · rcases hBr claim envBytes env r V callsA callsB tb a t R envT seeds hdec hroot hbind hread
      htable hsd hV hh hadm hall hload hshape hcro with hcol | hM
    · exact .inl ⟨callsA, callsB, IxVM.Consistency.hashedCollision_mono
        (fun _ hx => absurd hx List.not_mem_nil) (fun _ hc => hc) hcol⟩
    · exact .inr ⟨env, hdec, hroot, hbind, hread, hM, hkey⟩

/-- **Bridge V3 Lemma B over a self-hashed view (`admitsAligned_of_ixvm_selfHashed`)**:
concludes a genuine BLAKE3 collision or `AdmitsAligned`. -/
theorem admitsAligned_of_ixvm_selfHashed {X : WitnessProp} (hC : CircuitComposedWith.{u} X)
    (hBr : IxVMReadsAligned.{u} X)
    {dA dB : IxVM.Refinement.Digest} (hA : IxVMAccepts dA) (hB : IxVMAccepts dB)
    {bytesB : ByteArray} {spec a : _root_.Address}
    (hbB : Ix.Claim.de bytesB = .ok (Ix.Claim.binding spec a))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim} (hbA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hscope : IxVM.Consistency.InScopeTyping cA) {ctx : Ix.ClaimContext}
    (hctx : cA.context? = some ctx) (hab : ctx.binding = a)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address}
    (hseeds : IxVM.Consistency.ClaimSeeds cA V seeds)
    {claim : IxCC.Correct.Claim} {envBytes : ByteArray} {env : IxCC.Ixon.V3.Env} {r : EnvReading}
    (hdec : IxCC.Ixon.V3.decodeAnonymousEnv envBytes = .ok env) (hroot : env.root = claim.env)
    (hbind : env.bindingAddress = some claim.roleTable)
    (hread : readAligned env claim.kernelLimits = .ok r) (hkey : r.keyAt claim.target ≠ none)
    (htable : IxCC.Src.KernelFront.kaddr claim.roleTable = a) (hsd : SeedsAre env seeds)
    (hV : ViewHolds V env) (hself : IxVM.Consistency.SelfHashed V) :
    (∃ callsA callsB : Calls,
        IxVM.Consistency.GenuineCollision V
          (bytesA :: bytesB :: IxVM.Consistency.committedFootprint) (callsA ++ callsB)) ∨
      AdmitsAligned.{u} claim envBytes r :=
  (admitsAligned_of_ixvm hC hBr hA hB hbB hdB hbA hdA hscope hctx hab hseeds hdec hroot hbind hread
    hkey htable hsd hV).imp
    (fun ⟨callsA, callsB, hcol⟩ =>
      ⟨callsA, callsB, IxVM.Consistency.hashedCollision_genuine hself hcol⟩) id

/-! ## Phase-1 stream-reader and `ixonEnvOf` plumbing

These close the per-record plumbing gap noted in `InertSilent.lean`:
* `ixonEnvOf_consts_get?` / `ixonEnvOf_blobs_get?`: IxVM's view `ixonEnvOf env` holds every
  record/blob of `env` at its kernel address (for duplicate-free record/blob keys).
* `recordMap_getElem?_of_nodup` / `streamContext_store_eq`: `streamContext`'s store holds every
  decoded record of the stream at its address.
* `readStream_mem_silent` / `readStreamBare_mem_silent`: every silent record in an accepted
  `readStream` / `readStreamBare` stream is read to a single `SilentDecl` in the emitted
  declaration array (connecting `StreamRead.mem` + `streamContext_store_eq` +
  `canonical_decode_agrees` + `readRecord_silent_of_table`). -/

private theorem foldl_insert_getElem?_of_nodup {α β γ : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] {f : β → γ} :
    ∀ (l : List (α × β)) (m : Std.HashMap α γ),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∀ q ∈ l, p.1 == q.1 → p.1 = q.1) →
      ∀ (a : α) (b : β), (a, b) ∈ l →
        (l.foldl (fun acc x => acc.insert x.1 (f x.2)) m)[a]? = some (f b) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ hm; cases hm
  | cons x l ih =>
    intro m hnd hbeq a b hm
    simp only [List.foldl_cons]
    have hnd' : (l.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hnotin : x.1 ∉ l.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hbeq' : ∀ p ∈ l, ∀ q ∈ l, p.1 == q.1 → p.1 = q.1 :=
      fun p hp q hq => hbeq p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp hm with hxe | hm'
    · cases hxe
      have hpres : ∀ (l' : List (α × β)) (m' : Std.HashMap α γ),
          (∀ p ∈ l', (p.1 == a) = false) →
          (l'.foldl (fun acc y => acc.insert y.1 (f y.2)) m')[a]? = m'[a]? := by
        intro l'
        induction l' with
        | nil => intro _ _; rfl
        | cons y l' ih' =>
          intro m' hne
          simp only [List.foldl_cons]
          rw [ih' _ (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
          rw [Std.HashMap.getElem?_insert]
          simp [hne y List.mem_cons_self]
      rw [hpres l (m.insert a (f b))]
      · rw [Std.HashMap.getElem?_insert_self]
      · intro p hp
        cases h : (p.1 == a) with
        | false => rfl
        | true =>
          have heq := hbeq p (List.mem_cons_of_mem _ hp) (a, b) List.mem_cons_self h
          exact absurd (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩) hnotin
    · exact ih (m.insert x.1 (f x.2)) hnd' hbeq' a b hm'

/-- **`ixonEnvOf` holds every record's bytes at its kernel address** (when record addresses are
distinct, as `uniqueKeys` enforces). -/
theorem ixonEnvOf_consts_get? {env : IxCC.Ixon.V3.Env}
    (hnd : ((IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst).Nodup)
    {a : _root_.Address} {bytes : ByteArray}
    (hm : (a, bytes) ∈ (IxCC.Src.KernelFront.recordsOf env).toList) :
    (ixonEnvOf env).consts.get? a = some { buf := bytes, len := bytes.size } := by
  unfold ixonEnvOf
  simp only [Std.HashMap.get?_eq_getElem?, ← Array.foldl_toList]
  exact foldl_insert_getElem?_of_nodup (f := fun bs : ByteArray => ({ buf := bs, len := bs.size } : _root_.Ixon.LazyConstant))
    (IxCC.Src.KernelFront.recordsOf env).toList {} hnd
    (fun _ _ _ _ h => eq_of_beq h) a bytes hm

/-- **`ixonEnvOf` holds every blob's bytes at its kernel address** (when blob addresses are
distinct, as `uniqueKeys` enforces). -/
theorem ixonEnvOf_blobs_get? {env : IxCC.Ixon.V3.Env}
    (hnd : ((IxCC.Src.KernelFront.blobsOf env).map Prod.fst).Nodup)
    {a : _root_.Address} {bytes : ByteArray}
    (hm : (a, bytes) ∈ IxCC.Src.KernelFront.blobsOf env) :
    (ixonEnvOf env).blobs.get? a = some bytes := by
  unfold ixonEnvOf
  simp only [Std.HashMap.get?_eq_getElem?]
  exact foldl_insert_getElem?_of_nodup (f := id)
    (IxCC.Src.KernelFront.blobsOf env) {} hnd
    (fun _ _ _ _ h => eq_of_beq h) a bytes hm

private theorem foldl_recordMap_getElem?_of_nodup :
    ∀ (l : List (_root_.Address × _root_.Ixon.Constant))
      (m : Std.HashMap _root_.Address _root_.Ixon.Constant),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, m.contains p.1 = false) →
      ∀ (a : _root_.Address) (c : _root_.Ixon.Constant), (a, c) ∈ l →
        (l.foldl (fun acc (x : _root_.Address × _root_.Ixon.Constant) =>
          if acc.contains x.1 then acc else acc.insert x.1 x.2) m)[a]? = some c := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ hm; cases hm
  | cons x l ih =>
    intro m hnd hfresh a c hm
    simp only [List.foldl_cons]
    have hfx : m.contains x.1 = false := hfresh x List.mem_cons_self
    rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnd' : (l.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hnotin : x.1 ∉ l.map Prod.fst := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hm with hxe | hm'
    · cases hxe
      have hpres : ∀ (l' : List (_root_.Address × _root_.Ixon.Constant))
          (m' : Std.HashMap _root_.Address _root_.Ixon.Constant),
          m'[a]? = some c →
          (l'.foldl (fun acc (y : _root_.Address × _root_.Ixon.Constant) =>
            if acc.contains y.1 then acc else acc.insert y.1 y.2) m')[a]? = some c := by
        intro l'
        induction l' with
        | nil => intro _ hm'; exact hm'
        | cons y l' ih' =>
          intro m' hm'
          simp only [List.foldl_cons]
          apply ih'
          split
          · exact hm'
          · next hnc =>
            rw [Std.HashMap.getElem?_insert]
            split
            · next heq =>
              have hxy : y.1 = a := eq_of_beq heq
              subst hxy
              have hcont : m'.contains y.1 = true := by
                rw [Std.HashMap.contains_eq_isSome_getElem?, hm']; rfl
              exact absurd hcont hnc
            · exact hm'
      exact hpres l (m.insert a c) (by rw [Std.HashMap.getElem?_insert_self])
    · refine ih (m.insert x.1 x.2) hnd' ?_ a c hm'
      intro p hp
      rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff]
      refine ⟨?_, hfresh p (List.mem_cons_of_mem _ hp)⟩
      cases h : (x.1 == p.1) with
      | false => rfl
      | true =>
        have hxp : x.1 = p.1 := eq_of_beq h
        exact absurd (hxp ▸ List.mem_map.mpr ⟨p, hp, rfl⟩) hnotin

/-- **`recordMap` holds every record at its address**, whenever the record addresses are distinct. -/
theorem recordMap_getElem?_of_nodup {records : Array (_root_.Address × _root_.Ixon.Constant)}
    (hnd : (records.toList.map Prod.fst).Nodup)
    {a : _root_.Address} {c : _root_.Ixon.Constant} (hm : (a, c) ∈ records.toList) :
    (Reader.recordMap records)[a]? = some c := by
  unfold Reader.recordMap
  rw [← Array.foldl_toList]
  exact foldl_recordMap_getElem?_of_nodup records.toList {} hnd (fun _ _ => by simp) a c hm

/-- **`streamContext`'s store holds every decoded stream record at its address**, whenever the
stream's record addresses are distinct (as `readRecords_nodup` gives). -/
theorem streamContext_store_eq {hash : ByteArray → _root_.Address} {t : RoleTable}
    {pre : Reader.Prelude .anon} {constants : List (_root_.Address × _root_.Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef _root_.Address → Option ReducibilityHint}
    (hnd : (constants.map Prod.fst).Nodup)
    {a : _root_.Address} {c : _root_.Ixon.Constant} (hm : (a, c) ∈ constants) :
    (Admission.streamContext hash t pre constants blobs hint).store a = some c := by
  unfold Admission.streamContext Reader.contextOf Reader.contextWith
  dsimp only
  have hm' : (a, c) ∈ constants.toArray.toList := by simpa using hm
  have hnd' : (constants.toArray.toList.map Prod.fst).Nodup := by simpa using hnd
  rw [recordMap_getElem?_of_nodup hnd' hm']
  rfl

/-- **Stream-level silent-record theorem for `readStream`**: in an accepted `readStream` under a
valid table `t`, every record `(a, c)` in the stream whose bytes decode under `deConstantExact` to
a `SilentKind r c` record bound to `r` is read to a single `SilentDecl` appearing in the emitted
declaration array. -/
theorem readStream_mem_silent {hash : ByteArray → _root_.Address} {t : RoleTable}
    {pre : Reader.Prelude .anon} {constants : List (_root_.Address × _root_.Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {ev : Evidences .anon} {decls : Array (Declaration .anon)}
    (ht : t.check = .ok ())
    (hstream : Admission.readStream hash t pre constants blobs hint = .ok (ev, decls))
    {a : _root_.Address} {c : _root_.Ixon.Constant} {r : Role}
    (hm : (a, c) ∈ constants) (hk : SilentKind r c) (hbind : t.addressOf? r = some a) :
    ∃ st₀ rd d,
      Reader.readRecord (Admission.streamContext hash t pre constants blobs hint) st₀ a c = .ok rd ∧
      rd.decls = #[d] ∧ SilentDecl d ∧ d ∈ decls := by
  unfold Admission.readStream at hstream
  dsimp only at hstream
  cases hrr : Reader.readRecords (Admission.streamContext hash t pre constants blobs hint)
      pre.state constants.toArray with
  | error e => rw [hrr] at hstream; cases hstream
  | ok p =>
    obtain ⟨st, ds⟩ := p
    rw [hrr] at hstream
    simp only at hstream
    split at hstream
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hstream
      obtain ⟨_, rfl⟩ := hstream
      have hnd : (constants.map Prod.fst).Nodup := by
        simpa using Reader.readRecords_nodup hrr
      have hsr : Reader.StreamRead (Admission.streamContext hash t pre constants blobs hint)
          pre.state constants st ds := by
        simpa using Reader.readRecords_spec hrr
      obtain ⟨st₀, rd, hrd, hmemd⟩ := hsr.mem hm
      have hstore := streamContext_store_eq (hash := hash) (t := t) (pre := pre) (blobs := blobs)
        (hint := hint) hnd hm
      have hroles := streamContext_roles hash t pre constants blobs hint
      obtain ⟨d, hdecls, hsil⟩ := readRecord_silent_of_table ht hroles hk hbind hstore hrd
      refine ⟨st₀, rd, d, hrd, hdecls, hsil, hmemd d ?_⟩
      rw [hdecls]; simp
    · cases hstream

/-- Record-by-record specification of `readRecordsBare` (parallel to `Reader.StreamRead`). -/
inductive StreamReadBare {md : Mode} (cx : Reader.Ctx md) :
    Reader.State md → List (_root_.Address × _root_.Ixon.Constant) →
    Reader.State md → Array (Declaration md) → Prop where
  | nil {st : Reader.State md} : StreamReadBare cx st [] st #[]
  | cons {st st' : Reader.State md} {a : _root_.Address} {c : _root_.Ixon.Constant}
      {r : Reader.Read md} {rest : List (_root_.Address × _root_.Ixon.Constant)}
      {out : Array (Declaration md)}
      (read : Reader.readRecordBare cx st a c = .ok r)
      (tail : StreamReadBare cx (st.commit r) rest st' out) :
      StreamReadBare cx st ((a, c) :: rest) st' (r.decls ++ out)

theorem StreamReadBare.mem {md : Mode} {cx : Reader.Ctx md} {st st' : Reader.State md}
    {records : List (_root_.Address × _root_.Ixon.Constant)} {out : Array (Declaration md)}
    (h : StreamReadBare cx st records st' out) {a : _root_.Address} {c : _root_.Ixon.Constant}
    (hm : (a, c) ∈ records) :
    ∃ st₀ r, Reader.readRecordBare cx st₀ a c = .ok r ∧ ∀ d ∈ r.decls, d ∈ out := by
  induction h with
  | nil => simp at hm
  | @cons st _ a' c' r rest out read _ ih =>
    rcases List.mem_cons.mp hm with same | hm
    · cases same
      exact ⟨st, r, read, fun d hd => Array.mem_append_left _ hd⟩
    · obtain ⟨st₀, r₀, h₀, hd⟩ := ih hm
      exact ⟨st₀, r₀, h₀, fun d hd' => Array.mem_append_right _ (hd d hd')⟩

private theorem forIn_streamReadBare {md : Mode} {cx : Reader.Ctx md}
    {f : (_root_.Address × _root_.Ixon.Constant) × Nat →
      Std.HashSet _root_.Address × Reader.State md × Array (Declaration md) →
      Except (Reader.ReadError × Nat)
        (ForInStep (Std.HashSet _root_.Address × Reader.State md × Array (Declaration md)))}
    (hf : ∀ x s res, f x s = .ok res → ∃ r, Reader.readRecordBare cx s.2.1 x.1.1 x.1.2 = .ok r ∧
        res = .yield (s.1.insert x.1.1, s.2.1.commit r, s.2.2 ++ r.decls)) :
    ∀ (l : List ((_root_.Address × _root_.Ixon.Constant) × Nat)) (s res), forIn l s f = .ok res →
      ∃ out', StreamReadBare cx s.2.1 (l.map Prod.fst) res.2.1 out' ∧ res.2.2 = s.2.2 ++ out' := by
  intro l
  induction l with
  | nil =>
    intro s res h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨#[], .nil, by simp⟩
  | cons x l ih =>
    intro s res h
    rw [List.forIn_cons] at h
    cases hx : f x s with
    | error e => simp [hx, bind, Except.bind] at h
    | ok step =>
      obtain ⟨r, hr, rfl⟩ := hf x s step hx
      simp only [hx, bind, Except.bind] at h
      obtain ⟨out', hs, ho⟩ := ih _ _ h
      refine ⟨r.decls ++ out', ?_, ?_⟩
      · obtain ⟨⟨a, c⟩, i⟩ := x
        exact .cons hr hs
      · simp [ho, Array.append_assoc]

theorem readRecordsBare_spec {md : Mode} {cx : Reader.Ctx md} {st st' : Reader.State md}
    {records : Array (_root_.Address × _root_.Ixon.Constant)} {out : Array (Declaration md)}
    (h : Reader.readRecordsBare cx st records = .ok (st', out)) :
    StreamReadBare cx st records.toList st' out := by
  unfold Reader.readRecordsBare at h
  dsimp only at h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at h
  obtain ⟨res, hfor, hres⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  generalize hl : records.toList.zipIdx = l at hfor
  have key := forIn_streamReadBare (cx := cx) ?_ l _ res hfor
  · obtain ⟨out', hs, ho⟩ := key
    have hm : l.map Prod.fst = records.toList := by rw [← hl]; simp
    rw [hm] at hs
    simpa [ho] using hs
  · intro x s res h'
    split at h'
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h'
    · split at h'
      · rename_i r hr
        simp only [pure, Except.pure, Except.ok.injEq] at h'
        exact ⟨r, hr, h'.symm⟩
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h'

theorem readRecordsBare_nodup {md : Mode} {cx : Reader.Ctx md} {st st' : Reader.State md}
    {records : Array (_root_.Address × _root_.Ixon.Constant)} {out : Array (Declaration md)}
    (h : Reader.readRecordsBare cx st records = .ok (st', out)) :
    (records.toList.map Prod.fst).Nodup := by
  unfold Reader.readRecordsBare at h
  dsimp only at h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at h
  obtain ⟨res, hfor, _⟩ := except_bind_ok h
  have key := Reader.forIn_nodup ?_ _ _ res hfor
  · have hm : records.toList.zipIdx.map (·.1.1) = records.toList.map Prod.fst := by
      rw [show (fun y : (_root_.Address × _root_.Ixon.Constant) × Nat => y.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← List.map_map]
      simp
    rw [← hm]
    exact key.1
  · intro x s res h'
    split at h'
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h'
    · rename_i hnc
      split at h'
      · rename_i r hr
        simp only [pure, Except.pure, Except.ok.injEq] at h'
        exact ⟨by simpa using hnc, _, h'.symm⟩
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h'

/-- **Stream-level silent-record theorem for `readStreamBare`**: every `SilentKind` record in an
accepted `readStreamBare` stream is read to a single `SilentDecl` appearing in the emitted
declaration array (used by `readAligned`). -/
theorem readStreamBare_mem_silent {hash : ByteArray → _root_.Address} {t : RoleTable}
    {pre : Reader.Prelude .anon} {constants : List (_root_.Address × _root_.Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef _root_.Address → Option ReducibilityHint}
    {ev : Evidences .anon} {decls : Array (Declaration .anon)}
    (ht : t.check = .ok ())
    (hstream : Admission.readStreamBare hash t pre constants blobs hint = .ok (ev, decls))
    {a : _root_.Address} {c : _root_.Ixon.Constant} {r : Role}
    (hm : (a, c) ∈ constants) (hk : SilentKind r c) (hbind : t.addressOf? r = some a) :
    ∃ st₀ rd d,
      Reader.readRecord (Admission.streamContext hash t pre constants blobs hint) st₀ a c = .ok rd ∧
      rd.decls = #[d] ∧ SilentDecl d ∧ d ∈ decls := by
  unfold Admission.readStreamBare at hstream
  dsimp only at hstream
  cases hrr : Reader.readRecordsBare (Admission.streamContext hash t pre constants blobs hint)
      pre.state constants.toArray with
  | error e => rw [hrr] at hstream; cases hstream
  | ok p =>
    obtain ⟨st, ds⟩ := p
    rw [hrr] at hstream
    simp only at hstream
    split at hstream
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hstream
      obtain ⟨_, rfl⟩ := hstream
      have hnd : (constants.map Prod.fst).Nodup := by
        simpa using readRecordsBare_nodup hrr
      have hsr : StreamReadBare (Admission.streamContext hash t pre constants blobs hint)
          pre.state constants st ds := by
        simpa using readRecordsBare_spec hrr
      obtain ⟨st₀, rd, hrd_bare, hmemd⟩ := hsr.mem hm
      have hrd : Reader.readRecord (Admission.streamContext hash t pre constants blobs hint)
          st₀ a c = .ok rd := by
        unfold Reader.readRecordBare at hrd_bare
        rcases hk with ⟨-, ax, ha, -⟩ | ⟨-, dn, hd, -⟩
        · simpa [ha] using hrd_bare
        · simpa [hd] using hrd_bare
      have hstore := streamContext_store_eq (hash := hash) (t := t) (pre := pre) (blobs := blobs)
        (hint := hint) hnd hm
      have hroles := streamContext_roles hash t pre constants blobs hint
      obtain ⟨d, hdecls, hsil⟩ := readRecord_silent_of_table ht hroles hk hbind hstore hrd
      refine ⟨st₀, rd, d, hrd, hdecls, hsil, hmemd d ?_⟩
      rw [hdecls]; simp
    · cases hstream

end IxCC.Argument
