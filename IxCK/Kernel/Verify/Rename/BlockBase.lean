module

public import IxCK.Kernel.Verify.Rename.Native4
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Verify.CheckerF

@[expose] public section

/-!
# The renaming walk through the uniform installer: the data (`BlockBase`)

The renaming of every structure the uniform inductive installer
(`IxCK/Kernel/Inductives/BlockTail.lean`) threads — the block's shape
(`MemberShape`, `RecShape`, `BlockShape`, `BlockParts`), the positivity walk's
keys, holes, recorded normal forms and state, the recursor stage's majors,
class keys, slots, reads and auxiliary entries — each with its `Good P`; the
positivity walk's context, related (`NestCtxRel`); and the commutation of the
syntactic scans several stages share (`nestOcc`, `memberFree`,
`mentionsAnyConst`, `memberIdxAt?`, `instPisWith`, `replaceFVars`, `fvarB`)
with the renaming.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}

/-! ## Constructor lists -/

/-- Rename a constructor list (`(header, field count)` pairs). -/
def ctorsMap (f : md.Id → md'.Id) (cs : List (ConstantVal md × Nat)) :
    List (ConstantVal md' × Nat) :=
  cs.map fun c => (c.1.mapKeys f, c.2)

/-- A good constructor list. -/
def CtorsGood (P : KeyScope md) (cs : List (ConstantVal md × Nat)) : Prop :=
  ∀ c ∈ cs, c.1.Good P

@[simp] theorem ctorsMap_nil : ctorsMap f ([] : List (ConstantVal md × Nat)) = [] := rfl
@[simp] theorem ctorsMap_cons (c : ConstantVal md × Nat) (cs : List (ConstantVal md × Nat)) :
    ctorsMap f (c :: cs) = (c.1.mapKeys f, c.2) :: ctorsMap f cs := rfl
@[simp] theorem ctorsMap_append (as bs : List (ConstantVal md × Nat)) :
    ctorsMap f (as ++ bs) = ctorsMap f as ++ ctorsMap f bs := List.map_append
@[simp] theorem ctorsMap_length (cs : List (ConstantVal md × Nat)) :
    (ctorsMap f cs).length = cs.length := List.length_map _

@[simp] theorem CtorsGood.nil : CtorsGood P ([] : List (ConstantVal md × Nat)) :=
  fun _ h => nomatch h
@[simp] theorem ctorsGood_cons {c : ConstantVal md × Nat} {cs : List (ConstantVal md × Nat)} :
    CtorsGood P (c :: cs) ↔ c.1.Good P ∧ CtorsGood P cs := by
  simp [CtorsGood]
@[simp] theorem ctorsGood_append {as bs : List (ConstantVal md × Nat)} :
    CtorsGood P (as ++ bs) ↔ CtorsGood P as ∧ CtorsGood P bs :=
  ⟨fun h => ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩,
    fun h c hc => (List.mem_append.mp hc).elim (h.1 c) (h.2 c)⟩

/-! ## The block's shape -/

/-- Rename one member. -/
def MemberShape.mapKeys (f : md.Id → md'.Id) (ms : MemberShape md) : MemberShape md' :=
  ⟨ms.cvT.mapKeys f, ms.nIdx, ctorsMap f ms.ctors⟩

def MemberShape.Good (P : KeyScope md) (ms : MemberShape md) : Prop :=
  ms.cvT.Good P ∧ CtorsGood P ms.ctors

@[simp] theorem MemberShape.mapKeys_cvT (ms : MemberShape md) :
    (ms.mapKeys f).cvT = ms.cvT.mapKeys f := rfl
@[simp] theorem MemberShape.mapKeys_nIdx (ms : MemberShape md) :
    (ms.mapKeys f).nIdx = ms.nIdx := rfl
@[simp] theorem MemberShape.mapKeys_ctors (ms : MemberShape md) :
    (ms.mapKeys f).ctors = ctorsMap f ms.ctors := rfl

/-- Rename one recursor record. -/
def RecShape.mapKeys (f : md.Id → md'.Id) (rc : RecShape md) : RecShape md' :=
  ⟨rc.cvR.mapKeys f, rc.rP, rc.mI, rc.tgt, rc.rules.map (RecRule.mapKeys f)⟩

def RecShape.Good (P : KeyScope md) (rc : RecShape md) : Prop :=
  rc.cvR.Good P ∧ ∀ r ∈ rc.rules, r.Good P

@[simp] theorem RecShape.mapKeys_cvR (rc : RecShape md) :
    (rc.mapKeys f).cvR = rc.cvR.mapKeys f := rfl
@[simp] theorem RecShape.mapKeys_rP (rc : RecShape md) : (rc.mapKeys f).rP = rc.rP := rfl
@[simp] theorem RecShape.mapKeys_mI (rc : RecShape md) : (rc.mapKeys f).mI = rc.mI := rfl
@[simp] theorem RecShape.mapKeys_tgt (rc : RecShape md) : (rc.mapKeys f).tgt = rc.tgt := rfl
@[simp] theorem RecShape.mapKeys_rules (rc : RecShape md) :
    (rc.mapKeys f).rules = rc.rules.map (RecRule.mapKeys f) := rfl
@[simp] theorem RecShape.mapKeys_rhss (rc : RecShape md) :
    (rc.mapKeys f).rhss = rc.rhss.map (Expr.mapKeys f) := by
  simp only [RecShape.rhss, mapKeys_rules, List.map_map]
  rfl

/-- Rename a block's shape (members and recursor records; the counts, the
elimination level, the sort and the flags name no key). -/
def BlockShape.mapKeys (f : md.Id → md'.Id) (p : BlockShape md) : BlockShape md' :=
  ⟨p.members.map (MemberShape.mapKeys f), p.recs.map (RecShape.mapKeys f), p.nP, p.elim,
    p.resSort, p.large, p.isProp⟩

def BlockShape.Good (P : KeyScope md) (p : BlockShape md) : Prop :=
  (∀ ms ∈ p.members, ms.Good P) ∧ ∀ rc ∈ p.recs, rc.Good P

namespace BlockShape

variable (p : BlockShape md)

@[simp] theorem mapKeys_members : (p.mapKeys f).members = p.members.map (MemberShape.mapKeys f) :=
  rfl
@[simp] theorem mapKeys_recs : (p.mapKeys f).recs = p.recs.map (RecShape.mapKeys f) := rfl
@[simp] theorem mapKeys_nP : (p.mapKeys f).nP = p.nP := rfl
@[simp] theorem mapKeys_elim : (p.mapKeys f).elim = p.elim := rfl
@[simp] theorem mapKeys_resSort : (p.mapKeys f).resSort = p.resSort := rfl
@[simp] theorem mapKeys_large : (p.mapKeys f).large = p.large := rfl
@[simp] theorem mapKeys_isProp : (p.mapKeys f).isProp = p.isProp := rfl
@[simp] theorem mapKeys_k : (p.mapKeys f).k = p.k := List.length_map _

theorem numCtorsOf_map : ∀ ms : List (MemberShape md),
    numCtorsOf (ms.map (MemberShape.mapKeys f)) = numCtorsOf ms
  | [] => rfl
  | m :: ms => by simp [numCtorsOf, numCtorsOf_map ms, ctorsMap]

@[simp] theorem mapKeys_numCtors : (p.mapKeys f).numCtors = p.numCtors :=
  numCtorsOf_map _
@[simp] theorem mapKeys_offs (m : Nat) : (p.mapKeys f).offs m = p.offs m := by
  simp only [offs, mapKeys_members, ← List.map_take, numCtorsOf_map]
@[simp] theorem mapKeys_memberNames :
    (p.mapKeys f).memberNames = p.memberNames.map (Key.map f) := by
  simp [memberNames, Function.comp_def]
@[simp] theorem mapKeys_nIdxs : (p.mapKeys f).nIdxs = p.nIdxs := by
  simp [nIdxs, Function.comp_def]
@[simp] theorem mapKeys_lps : (p.mapKeys f).lps = p.lps := by
  simp only [lps, mapKeys_members]
  cases p.members <;> rfl
@[simp] theorem mapKeys_allCtors : (p.mapKeys f).allCtors = ctorsMap f p.allCtors := by
  simp only [allCtors, mapKeys_members, List.map_map, ctorsMap, List.map_flatten]
  rfl

@[simp] theorem mapKeys_recTgtAt (r : Nat) : (p.mapKeys f).recTgtAt r = p.recTgtAt r := by
  simp only [recTgtAt, mapKeys_recs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.recs[r]? <;> rfl
@[simp] theorem mapKeys_rulePrefixAt (r : Nat) :
    (p.mapKeys f).rulePrefixAt r = p.rulePrefixAt r := by
  simp only [rulePrefixAt, mapKeys_recs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.recs[r]? <;> rfl
@[simp] theorem mapKeys_majorIdxAt (r : Nat) : (p.mapKeys f).majorIdxAt r = p.majorIdxAt r := by
  simp only [majorIdxAt, mapKeys_recs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.recs[r]? <;> rfl
@[simp] theorem mapKeys_withSort (s : Level) :
    (p.mapKeys f).withSort s = (p.withSort s).mapKeys f := rfl

theorem Good.withSort {p : BlockShape md} (h : p.Good P) (s : Level) : (p.withSort s).Good P := h

theorem Good.member {p : BlockShape md} (h : p.Good P) {ms : MemberShape md}
    (hm : ms ∈ p.members) : ms.Good P := h.1 ms hm

theorem Good.rec {p : BlockShape md} (h : p.Good P) {rc : RecShape md}
    (hm : rc ∈ p.recs) : rc.Good P := h.2 rc hm

theorem Good.memberNames {p : BlockShape md} (h : p.Good P) : ∀ k ∈ p.memberNames, k.Good P := by
  intro k hk
  simp only [BlockShape.memberNames, List.mem_map] at hk
  obtain ⟨ms, hms, rfl⟩ := hk
  exact (h.1 ms hms).1.1

theorem Good.allCtors {p : BlockShape md} (h : p.Good P) : CtorsGood P p.allCtors := by
  intro c hc
  simp only [BlockShape.allCtors, List.mem_flatten, List.mem_map] at hc
  obtain ⟨_, ⟨ms, hms, rfl⟩, hc⟩ := hc
  exact (h.1 ms hms).2 c hc

end BlockShape

/-- Rename the recogniser's output. -/
def BlockParts.mapKeys (f : md.Id → md'.Id) (p : BlockParts md) : BlockParts md' :=
  ⟨p.toBlockShape.mapKeys f⟩

abbrev BlockParts.Good (P : KeyScope md) (p : BlockParts md) : Prop := p.toBlockShape.Good P

@[simp] theorem BlockParts.mapKeys_toBlockShape (p : BlockParts md) :
    (p.mapKeys f).toBlockShape = p.toBlockShape.mapKeys f := rfl
@[simp] theorem BlockParts.mapKeys_complete (p₀ : BlockParts md) (p₁ : BlockShape md) :
    (p₀.mapKeys f).complete (p₁.mapKeys f) = (p₀.complete p₁).mapKeys f := rfl
@[simp] theorem BlockParts.mapKeys_members (p : BlockParts md) :
    (p.mapKeys f).members = p.members.map (MemberShape.mapKeys f) := rfl
@[simp] theorem BlockParts.mapKeys_recs (p : BlockParts md) :
    (p.mapKeys f).recs = p.recs.map (RecShape.mapKeys f) := rfl
@[simp] theorem BlockParts.mapKeys_nP (p : BlockParts md) : (p.mapKeys f).nP = p.nP := rfl

/-! ## The positivity walk's data -/

def NestKey.mapKeys (f : md.Id → md'.Id) (k : NestKey md) : NestKey md' :=
  ⟨k.cname.map f, k.lvls, k.ds.map (Expr.mapKeys f)⟩

def NestKey.Good (P : KeyScope md) (k : NestKey md) : Prop :=
  k.cname.Good P ∧ Expr.GoodList P k.ds

@[simp] theorem NestKey.mapKeys_cname (k : NestKey md) : (k.mapKeys f).cname = k.cname.map f := rfl
@[simp] theorem NestKey.mapKeys_lvls (k : NestKey md) : (k.mapKeys f).lvls = k.lvls := rfl
@[simp] theorem NestKey.mapKeys_ds (k : NestKey md) :
    (k.mapKeys f).ds = k.ds.map (Expr.mapKeys f) := rfl
@[simp] theorem NestKey.mapKeys_mk (c : Key md) (us : List Level) (ds : List (Expr md)) :
    (NestKey.mk c us ds).mapKeys f = ⟨c.map f, us, ds.map (Expr.mapKeys f)⟩ := rfl

/-- Renaming reflects equality of good keys. -/
theorem NestKey.mapKeys_inj (hf : InjOn f P) {a b : NestKey md} (ha : a.Good P) (hb : b.Good P)
    (h : a.mapKeys f = b.mapKeys f) : a = b := by
  obtain ⟨c, us, ds⟩ := a
  obtain ⟨c', us', ds'⟩ := b
  simp only [mapKeys, NestKey.mk.injEq] at h
  simp only [Good] at ha hb
  rw [Key.map_inj hf ha.1 hb.1 h.1, h.2.1, Expr.mapKeys_list_inj hf ha.2 hb.2 h.2.2]

theorem NestKey.mapKeys_beq (hf : InjOn f P) {a b : NestKey md} (ha : a.Good P) (hb : b.Good P) :
    (a.mapKeys f == b.mapKeys f) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨NestKey.mapKeys_inj hf ha hb, fun h => h ▸ rfl⟩

def NestHole.mapKeys (f : md.Id → md'.Id) (h : NestHole md) : NestHole md' :=
  ⟨h.key.mapKeys f, h.base⟩

def NestHole.Good (P : KeyScope md) (h : NestHole md) : Prop := h.key.Good P

@[simp] theorem NestHole.mapKeys_key (h : NestHole md) : (h.mapKeys f).key = h.key.mapKeys f := rfl
@[simp] theorem NestHole.mapKeys_base (h : NestHole md) : (h.mapKeys f).base = h.base := rfl

def NestCtorNf.mapKeys (f : md.Id → md'.Id) (e : NestCtorNf md) : NestCtorNf md' :=
  ⟨e.ctor.map f, e.lvls, e.ds.map (Expr.mapKeys f), e.ty.mapKeys f⟩

def NestCtorNf.Good (P : KeyScope md) (e : NestCtorNf md) : Prop :=
  e.ctor.Good P ∧ Expr.GoodList P e.ds ∧ e.ty.Good P

@[simp] theorem NestCtorNf.mapKeys_ctor (e : NestCtorNf md) : (e.mapKeys f).ctor = e.ctor.map f :=
  rfl
@[simp] theorem NestCtorNf.mapKeys_lvls (e : NestCtorNf md) : (e.mapKeys f).lvls = e.lvls := rfl
@[simp] theorem NestCtorNf.mapKeys_ds (e : NestCtorNf md) :
    (e.mapKeys f).ds = e.ds.map (Expr.mapKeys f) := rfl
@[simp] theorem NestCtorNf.mapKeys_ty (e : NestCtorNf md) : (e.mapKeys f).ty = e.ty.mapKeys f := rfl

def NestState.mapKeys (f : md.Id → md'.Id) (st : NestState md) : NestState md' :=
  ⟨st.keys.map (NestKey.mapKeys f), st.active.map (NestKey.mapKeys f),
    st.ctorNfs.map (NestCtorNf.mapKeys f)⟩

def NestState.Good (P : KeyScope md) (st : NestState md) : Prop :=
  (∀ k ∈ st.keys, k.Good P) ∧ (∀ k ∈ st.active, k.Good P) ∧ ∀ e ∈ st.ctorNfs, e.Good P

@[simp] theorem NestState.mapKeys_keys (st : NestState md) :
    (st.mapKeys f).keys = st.keys.map (NestKey.mapKeys f) := rfl
@[simp] theorem NestState.mapKeys_active (st : NestState md) :
    (st.mapKeys f).active = st.active.map (NestKey.mapKeys f) := rfl
@[simp] theorem NestState.mapKeys_ctorNfs (st : NestState md) :
    (st.mapKeys f).ctorNfs = st.ctorNfs.map (NestCtorNf.mapKeys f) := rfl

theorem NestState.mapKeys_empty : (({} : NestState md)).mapKeys f = {} := by
  unfold NestState.mapKeys
  simp

theorem NestState.good_empty : ({} : NestState md).Good P := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> simp at h

/-- **The positivity walk's context, renamed**: the members' names and the
parameters renamed, the counts, levels and sort kept, and the lookup answering
renamed at good keys (with good answers). -/
structure NestCtxRel (P : KeyScope md) (f : md.Id → md'.Id) (ctx : NestCtx md)
    (ctx' : NestCtx md') : Prop where
  inj : InjOn f P
  names : ctx'.names = ctx.names.map (Key.map f)
  lps : ctx'.lps = ctx.lps
  nP : ctx'.nP = ctx.nP
  nIdxs : ctx'.nIdxs = ctx.nIdxs
  params : ctx'.params = ctx.params.map (Expr.mapKeys f)
  sort : ctx'.sort = ctx.sort
  find : ∀ k : Key md, k.Good P → ctx'.find? (k.map f) = (ctx.find? k).map (ConstantInfo.mapKeys f)
  good : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → ctx.find? k = some c → c.Good P
  namesGood : ∀ k ∈ ctx.names, k.Good P
  paramsGood : Expr.GoodList P ctx.params

/-- The block's context at related environments is related. -/
theorem BlockShape.nestCtx_rel {L : Env md → Env md' → Prop} {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) {params : List (Expr md)}
    (hps : Expr.GoodList P params) :
    NestCtxRel P f (p.nestCtx params env.find?)
      ((p.mapKeys f).nestCtx (params.map (Expr.mapKeys f)) env'.find?) :=
  ⟨hE.inj, by simp [BlockShape.nestCtx], by simp [BlockShape.nestCtx],
    by simp [BlockShape.nestCtx], by simp [BlockShape.nestCtx], rfl, rfl, hE.find, hE.good,
    hp.memberNames, hps⟩

@[simp] theorem NestCtxRel.hiAt {ctx : NestCtx md} {ctx' : NestCtx md'} (h : NestCtxRel P f ctx ctx')
    (nf : Nat) : ctx'.hiAt nf = ctx.hiAt nf := by
  simp only [NestCtx.hiAt, h.nP, h.names, List.length_map]

/-! ## The recursor stage's data -/

def TargetMajor.mapKeys (f : md.Id → md'.Id) (M : TargetMajor md) : TargetMajor md' :=
  ⟨M.ind.map f, M.lvls, M.ds.map (Expr.mapKeys f), M.nPc, M.nIdx, ctorsMap f M.ctors, M.member,
    M.pfvs.map (Expr.mapKeys f), M.nfs.map (NestCtorNf.mapKeys f)⟩

def TargetMajor.Good (P : KeyScope md) (M : TargetMajor md) : Prop :=
  M.ind.Good P ∧ Expr.GoodList P M.ds ∧ CtorsGood P M.ctors ∧ Expr.GoodList P M.pfvs ∧
    ∀ e ∈ M.nfs, e.Good P

@[simp] theorem TargetMajor.mapKeys_ind (M : TargetMajor md) : (M.mapKeys f).ind = M.ind.map f := rfl
@[simp] theorem TargetMajor.mapKeys_lvls (M : TargetMajor md) : (M.mapKeys f).lvls = M.lvls := rfl
@[simp] theorem TargetMajor.mapKeys_ds (M : TargetMajor md) :
    (M.mapKeys f).ds = M.ds.map (Expr.mapKeys f) := rfl
@[simp] theorem TargetMajor.mapKeys_nPc (M : TargetMajor md) : (M.mapKeys f).nPc = M.nPc := rfl
@[simp] theorem TargetMajor.mapKeys_nIdx (M : TargetMajor md) : (M.mapKeys f).nIdx = M.nIdx := rfl
@[simp] theorem TargetMajor.mapKeys_ctors (M : TargetMajor md) :
    (M.mapKeys f).ctors = ctorsMap f M.ctors := rfl
@[simp] theorem TargetMajor.mapKeys_member (M : TargetMajor md) :
    (M.mapKeys f).member = M.member := rfl
@[simp] theorem TargetMajor.mapKeys_pfvs (M : TargetMajor md) :
    (M.mapKeys f).pfvs = M.pfvs.map (Expr.mapKeys f) := rfl
@[simp] theorem TargetMajor.mapKeys_nfs (M : TargetMajor md) :
    (M.mapKeys f).nfs = M.nfs.map (NestCtorNf.mapKeys f) := rfl

def ClassKey.mapKeys (f : md.Id → md'.Id) (k : ClassKey md) : ClassKey md' :=
  ⟨k.ind.map f, k.lvls, k.ds.map (Expr.mapKeys f)⟩

def ClassKey.Good (P : KeyScope md) (k : ClassKey md) : Prop :=
  k.ind.Good P ∧ Expr.GoodList P k.ds

@[simp] theorem ClassKey.mapKeys_ind (k : ClassKey md) : (k.mapKeys f).ind = k.ind.map f := rfl
@[simp] theorem ClassKey.mapKeys_lvls (k : ClassKey md) : (k.mapKeys f).lvls = k.lvls := rfl
@[simp] theorem ClassKey.mapKeys_ds (k : ClassKey md) :
    (k.mapKeys f).ds = k.ds.map (Expr.mapKeys f) := rfl

def ClassSlot.mapKeys (f : md.Id → md'.Id) : ClassSlot md → ClassSlot md'
  | .motive k => .motive (k.mapKeys f)
  | .minor c C ihs => .minor c (C.map f) ihs

def ClassSlot.Good (P : KeyScope md) : ClassSlot md → Prop
  | .motive k => k.Good P
  | .minor _ C _ => C.Good P

attribute [simp] ClassSlot.mapKeys.eq_1 ClassSlot.mapKeys.eq_2 ClassSlot.Good.eq_1
  ClassSlot.Good.eq_2

def ClassRead.mapKeys (f : md.Id → md'.Id) (r : ClassRead md) : ClassRead md' :=
  ⟨r.slots.map (ClassSlot.mapKeys f), r.recCls⟩

def ClassRead.Good (P : KeyScope md) (r : ClassRead md) : Prop := ∀ s ∈ r.slots, s.Good P

@[simp] theorem ClassRead.mapKeys_slots (r : ClassRead md) :
    (r.mapKeys f).slots = r.slots.map (ClassSlot.mapKeys f) := rfl
@[simp] theorem ClassRead.mapKeys_recCls (r : ClassRead md) : (r.mapKeys f).recCls = r.recCls := rfl

def AuxClassEntry.mapKeys (f : md.Id → md'.Id) (e : AuxClassEntry md) : AuxClassEntry md' :=
  ⟨e.ind.map f, e.lvls, e.ds.map (Expr.mapKeys f)⟩

def AuxClassEntry.Good (P : KeyScope md) (e : AuxClassEntry md) : Prop :=
  e.ind.Good P ∧ Expr.GoodList P e.ds

@[simp] theorem AuxClassEntry.mapKeys_ind (e : AuxClassEntry md) :
    (e.mapKeys f).ind = e.ind.map f := rfl
@[simp] theorem AuxClassEntry.mapKeys_lvls (e : AuxClassEntry md) : (e.mapKeys f).lvls = e.lvls :=
  rfl
@[simp] theorem AuxClassEntry.mapKeys_ds (e : AuxClassEntry md) :
    (e.mapKeys f).ds = e.ds.map (Expr.mapKeys f) := rfl

/-- Rename the generated recursor family (`genRecCheck`'s first output). -/
def recOutMap (f : md.Id → md'.Id) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) :
    List (ConstantVal md' × TargetMajor md' × List (Expr md')) :=
  out.map fun x => (x.1.mapKeys f, x.2.1.mapKeys f, x.2.2.map (Expr.mapKeys f))

def RecOutGood (P : KeyScope md) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) :
    Prop :=
  ∀ x ∈ out, x.1.Good P ∧ x.2.1.Good P ∧ Expr.GoodList P x.2.2

/-! ## Indexed environments built from an environment -/

theorem FEnv.push_mkFEnv (env : Env md) (c : ConstantInfo md) :
    (mkFEnv env).push c = mkFEnv ⟨c :: env.consts⟩ := rfl

theorem consBlockRecsBareF_mkFEnv (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × Nat)) (env : Env md),
      consBlockRecsBareF p m l (mkFEnv env) = mkFEnv (consBlockRecsBare p m l env)
  | _, [], _ => rfl
  | m, (cv, n) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare, FEnv.push_mkFEnv]
    exact consBlockRecsBareF_mkFEnv p (m + 1) rest _

theorem consBlockRecsTF_mkFEnv (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      consBlockRecsTF find? resolves p m l (mkFEnv env) =
        mkFEnv (consBlockRecsT find? resolves p m l env)
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, env => by
    simp only [consBlockRecsTF, consBlockRecsT, FEnv.push_mkFEnv]
    exact consBlockRecsTF_mkFEnv find? resolves p (m + 1) rest _

@[simp] theorem StructWalkers.plain_resolve_mkFEnv (env : Env md) (e : Expr md) :
    (StructWalkers.plain (md := md)).resolve (mkFEnv env) e = e.constsResolve env :=
  constsResolveF_eq env e

@[simp] theorem ShadowOps.ofOps_opsAt {m : Type → Type} [Pure m] (ops : (CheckerOps md) m)
    (fe : FEnv md) : (ShadowOps.ofOps ops).opsAt fe = ops := rfl
@[simp] theorem ShadowOps.ofOps_opsRuleR {m : Type → Type} [Pure m] (ops : (CheckerOps md) m)
    (fe : FEnv md) : (ShadowOps.ofOps ops).opsRuleR fe = ops := rfl
@[simp] theorem ShadowOps.ofOps_flush {m : Type → Type} [Pure m] (ops : (CheckerOps md) m) :
    (ShadowOps.ofOps ops).flush = Pure.pure () := rfl
@[simp] theorem ShadowOps.ofOps_walkers {m : Type → Type} [Pure m] (ops : (CheckerOps md) m) :
    (ShadowOps.ofOps ops).walkers = StructWalkers.plain := rfl

/-! ## Shared syntactic scans at renamed arguments -/

theorem Expr.fvarB_mapKeys (e : Expr md) : (e.mapKeys f).fvarB = e.fvarB := by
  rw [Expr.fvarB_eq, Expr.fvarB_eq, Expr.fvarRange_mapKeys]

/-- `findIdx?` of a renamed good key in a renamed good list. -/
theorem findIdx?_beq_map (hf : InjOn f P) {l : List (Key md)} (hl : ∀ k ∈ l, k.Good P)
    {k : Key md} (hk : k.Good P) :
    (l.map (Key.map f)).findIdx? (· == k.map f) = l.findIdx? (· == k) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    simp only [List.map_cons, List.findIdx?_cons, Key.map_beq hf hl.1 hk, ih hl.2]

theorem Expr.memberFree_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) :
    ∀ {e : Expr md}, e.Good P → (e.mapKeys f).memberFree (names.map (Key.map f)) = e.memberFree names
  | .bvar _, _ | .sort _, _ | .fvar _ _, _ | .lit _, _ => rfl
  | .const n _, he => by
    simp only [Expr.mapKeys, Expr.memberFree, contains_map_ren hf hn he]
  | .app a b, he => by
    simp only [Expr.mapKeys, Expr.memberFree, Expr.memberFree_map hf hn he.1,
      Expr.memberFree_map hf hn he.2]
  | .lam t b _, he => by
    simp only [Expr.mapKeys, Expr.memberFree, Expr.memberFree_map hf hn he.1,
      Expr.memberFree_map hf hn he.2]
  | .forallE t b _, he => by
    simp only [Expr.mapKeys, Expr.memberFree, Expr.memberFree_map hf hn he.1,
      Expr.memberFree_map hf hn he.2]
  | .letE t v b _, he => by
    simp only [Expr.mapKeys, Expr.memberFree, Expr.memberFree_map hf hn he.1,
      Expr.memberFree_map hf hn he.2.1, Expr.memberFree_map hf hn he.2.2]
  | .proj s _ e, he => by
    simp only [Expr.mapKeys, Expr.memberFree, contains_map_ren hf hn he.1,
      Expr.memberFree_map hf hn he.2]

theorem Expr.mentionsAnyConst_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) :
    ∀ {e : Expr md}, e.Good P →
      (e.mapKeys f).mentionsAnyConst (names.map (Key.map f)) = e.mentionsAnyConst names
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar _ t, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, Expr.mentionsAnyConst_map hf hn (e := t) he]
  | .const n _, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, contains_map_ren hf hn he]
  | .app a b, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, Expr.mentionsAnyConst_map hf hn he.1,
      Expr.mentionsAnyConst_map hf hn he.2]
  | .lam t b _, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, Expr.mentionsAnyConst_map hf hn he.1,
      Expr.mentionsAnyConst_map hf hn he.2]
  | .forallE t b _, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, Expr.mentionsAnyConst_map hf hn he.1,
      Expr.mentionsAnyConst_map hf hn he.2]
  | .letE t v b _, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, Expr.mentionsAnyConst_map hf hn he.1,
      Expr.mentionsAnyConst_map hf hn he.2.1, Expr.mentionsAnyConst_map hf hn he.2.2]
  | .proj s _ e, he => by
    simp only [Expr.mapKeys, Expr.mentionsAnyConst, contains_map_ren hf hn he.1,
      Expr.mentionsAnyConst_map hf hn he.2]

theorem Expr.mentionsAnyConstMemo_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) {e : Expr md} (he : e.Good P) :
    (e.mapKeys f).mentionsAnyConstMemo (names.map (Key.map f)) = e.mentionsAnyConstMemo names := by
  rw [Expr.mentionsAnyConstMemo_eq, Expr.mentionsAnyConstMemo_eq, Expr.mentionsAnyConst_map hf hn he]

theorem Expr.nestOcc_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lo hi : Nat) :
    ∀ {e : Expr md}, e.Good P →
      (e.mapKeys f).nestOcc (names.map (Key.map f)) lo hi = e.nestOcc names lo hi
  | .bvar _, _ | .sort _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .const n _, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, contains_map_ren hf hn he]
  | .app a b, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, Expr.nestOcc_map hf hn lo hi he.1,
      Expr.nestOcc_map hf hn lo hi he.2]
  | .lam t b _, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, Expr.nestOcc_map hf hn lo hi he.1,
      Expr.nestOcc_map hf hn lo hi he.2]
  | .forallE t b _, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, Expr.nestOcc_map hf hn lo hi he.1,
      Expr.nestOcc_map hf hn lo hi he.2]
  | .letE t v b _, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, Expr.nestOcc_map hf hn lo hi he.1,
      Expr.nestOcc_map hf hn lo hi he.2.1, Expr.nestOcc_map hf hn lo hi he.2.2]
  | .proj s _ e, he => by
    simp only [Expr.mapKeys, Expr.nestOcc, contains_map_ren hf hn he.1,
      Expr.nestOcc_map hf hn lo hi he.2]

theorem Expr.nestOccMemo_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lo hi : Nat) {e : Expr md} (he : e.Good P) :
    (e.mapKeys f).nestOccMemo (names.map (Key.map f)) lo hi = e.nestOccMemo names lo hi := by
  rw [Expr.nestOccMemo_eq, Expr.nestOccMemo_eq, Expr.nestOcc_map hf hn lo hi he]

theorem memberIdxAt?_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lvls : List Level) {e : Expr md} (he : e.Good P) :
    memberIdxAt? (names.map (Key.map f)) lvls (e.mapKeys f) = memberIdxAt? names lvls e := by
  cases e with
  | const n us =>
    simp only [Expr.mapKeys, memberIdxAt?]
    rw [findIdx?_beq_map hf hn he]
  | _ => rfl

theorem instPisWith_map : ∀ (as : List (Expr md)) (e : Expr md),
    instPisWith (as.map (Expr.mapKeys f)) (e.mapKeys f) = (instPisWith as e).map (Expr.mapKeys f)
  | [], _ => rfl
  | a :: as, .forallE _ body _ => by
    simp only [List.map_cons, Expr.mapKeys, instPisWith]
    rw [← Expr.mapKeys_instantiate1, instPisWith_map as]
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

theorem instPisWith_good : ∀ {as : List (Expr md)} {e r : Expr md}, Expr.GoodList P as → e.Good P →
    instPisWith as e = some r → r.Good P
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ body _, r, ha, he, h => by
    simp only [Expr.goodList_cons] at ha
    simp only [instPisWith] at h
    exact instPisWith_good ha.2 (he.2.instantiate1 ha.1 _) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h
  | _ :: _, .lam _ _ _, _, _, _, h | _ :: _, .letE _ _ _ _, _, _, _, h
  | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => nomatch h

/-- `replaceFVars` at a renamed replacement and a renamed term. -/
theorem Expr.replaceFVars_map {g : Nat → Option (Expr md)} {g' : Nat → Option (Expr md')}
    (hg : ∀ i, g' i = (g i).map (Expr.mapKeys f)) :
    ∀ e : Expr md, (e.mapKeys f).replaceFVars g' = (e.replaceFVars g).mapKeys f
  | .bvar _ | .sort _ | .lit _ | .const _ _ => rfl
  | .fvar i t => by
    simp only [Expr.mapKeys, Expr.replaceFVars, hg i]
    cases g i <;> rfl
  | .app a b => by
    simp only [Expr.mapKeys, Expr.replaceFVars, Expr.replaceFVars_map hg a,
      Expr.replaceFVars_map hg b]
  | .lam t b _ => by
    simp only [Expr.mapKeys, Expr.replaceFVars, Expr.replaceFVars_map hg t,
      Expr.replaceFVars_map hg b]
  | .forallE t b _ => by
    simp only [Expr.mapKeys, Expr.replaceFVars, Expr.replaceFVars_map hg t,
      Expr.replaceFVars_map hg b]
  | .letE t v b _ => by
    simp only [Expr.mapKeys, Expr.replaceFVars, Expr.replaceFVars_map hg t,
      Expr.replaceFVars_map hg v, Expr.replaceFVars_map hg b]
  | .proj s i e => by
    simp only [Expr.mapKeys, Expr.replaceFVars, Expr.replaceFVars_map hg e]

theorem Expr.replaceFVars_good {g : Nat → Option (Expr md)}
    (hg : ∀ i r, g i = some r → r.Good P) :
    ∀ {e : Expr md}, e.Good P → (e.replaceFVars g).Good P
  | .bvar _, _ | .sort _, _ => trivial
  | .lit _, h | .const _ _, h => h
  | .fvar i t, h => by
    simp only [Expr.replaceFVars]
    cases hgi : g i with
    | none => exact h
    | some r => exact hg i r hgi
  | .app a b, h => ⟨Expr.replaceFVars_good hg h.1, Expr.replaceFVars_good hg h.2⟩
  | .lam t b _, h => ⟨Expr.replaceFVars_good hg h.1, Expr.replaceFVars_good hg h.2⟩
  | .forallE t b _, h => ⟨Expr.replaceFVars_good hg h.1, Expr.replaceFVars_good hg h.2⟩
  | .letE t v b _, h =>
    ⟨Expr.replaceFVars_good hg h.1, Expr.replaceFVars_good hg h.2.1,
      Expr.replaceFVars_good hg h.2.2⟩
  | .proj s i e, h => ⟨h.1, Expr.replaceFVars_good hg h.2⟩

theorem Expr.replaceFVarsMemo_map {g : Nat → Option (Expr md)} {g' : Nat → Option (Expr md')}
    (hg : ∀ i, g' i = (g i).map (Expr.mapKeys f)) (e : Expr md) :
    (e.mapKeys f).replaceFVarsMemo g' = (e.replaceFVarsMemo g).mapKeys f := by
  rw [Expr.replaceFVarsMemo_eq, Expr.replaceFVarsMemo_eq, Expr.replaceFVars_map hg]

theorem Expr.replaceFVarsMemo_good {g : Nat → Option (Expr md)}
    (hg : ∀ i r, g i = some r → r.Good P) {e : Expr md} (he : e.Good P) :
    (e.replaceFVarsMemo g).Good P := by
  rw [Expr.replaceFVarsMemo_eq]
  exact Expr.replaceFVars_good hg he

/-- Syntactic equality modulo metadata and level equivalence, at renamed good terms. -/
theorem exprEqGeran_map (hf : InjOn f P) :
    ∀ {a b : Expr md}, a.Good P → b.Good P → exprEqGeran (a.mapKeys f) (b.mapKeys f) = exprEqGeran a b := by
  intro a
  induction a with
  | bvar i => intro b _ _; cases b <;> rfl
  | fvar i t _ => intro b _ _; cases b <;> rfl
  | sort u => intro b _ _; cases b <;> rfl
  | lit l => intro b _ _; cases b <;> rfl
  | const n us =>
    intro b ha hb
    cases b with
    | const n' us' =>
      simp only [Expr.mapKeys, exprEqGeran, Key.map_beq hf (show n.Good P from ha)
        (show n'.Good P from hb)]
    | _ => rfl
  | app a₁ a₂ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | app b₁ b₂ => simp only [Expr.mapKeys, exprEqGeran, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | lam t₁ b₁ m₁ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | lam t₂ b₂ m₂ => simp only [Expr.mapKeys, exprEqGeran, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | forallE t₁ b₁ m₁ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | forallE t₂ b₂ m₂ => simp only [Expr.mapKeys, exprEqGeran, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | letE t₁ v₁ b₁ l₁ ih₁ ih₂ ih₃ =>
    intro b ha hb
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [Expr.mapKeys, exprEqGeran, ih₁ ha.1 hb.1, ih₂ ha.2.1 hb.2.1, ih₃ ha.2.2 hb.2.2]
    | _ => rfl
  | proj s i e ih =>
    intro b ha hb
    cases b with
    | proj s' i' e' =>
      simp only [Expr.mapKeys, exprEqGeran, Key.map_beq hf ha.1 hb.1, ih ha.2 hb.2]
    | _ => rfl

/-- Syntactic equality modulo binder display/let metadata and level equivalence, checking `pw`,
at renamed good terms. -/
theorem exprEqPW_map (hf : InjOn f P) :
    ∀ {a b : Expr md}, a.Good P → b.Good P → exprEqPW (a.mapKeys f) (b.mapKeys f) = exprEqPW a b := by
  intro a
  induction a with
  | bvar i => intro b _ _; cases b <;> rfl
  | fvar i t _ => intro b _ _; cases b <;> rfl
  | sort u => intro b _ _; cases b <;> rfl
  | lit l => intro b _ _; cases b <;> rfl
  | const n us =>
    intro b ha hb
    cases b with
    | const n' us' =>
      simp only [Expr.mapKeys, exprEqPW, Key.map_beq hf (show n.Good P from ha)
        (show n'.Good P from hb)]
    | _ => rfl
  | app a₁ a₂ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | app b₁ b₂ => simp only [Expr.mapKeys, exprEqPW, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | lam t₁ b₁ m₁ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | lam t₂ b₂ m₂ => simp only [Expr.mapKeys, exprEqPW, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | forallE t₁ b₁ m₁ ih₁ ih₂ =>
    intro b ha hb
    cases b with
    | forallE t₂ b₂ m₂ => simp only [Expr.mapKeys, exprEqPW, ih₁ ha.1 hb.1, ih₂ ha.2 hb.2]
    | _ => rfl
  | letE t₁ v₁ b₁ l₁ ih₁ ih₂ ih₃ =>
    intro b ha hb
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [Expr.mapKeys, exprEqPW, ih₁ ha.1 hb.1, ih₂ ha.2.1 hb.2.1, ih₃ ha.2.2 hb.2.2]
    | _ => rfl
  | proj s i e ih =>
    intro b ha hb
    cases b with
    | proj s' i' e' =>
      simp only [Expr.mapKeys, exprEqPW, Key.map_beq hf ha.1 hb.1, ih ha.2 hb.2]
    | _ => rfl

theorem exprListEqGeran_map (hf : InjOn f P) :
    ∀ {as bs : List (Expr md)}, Expr.GoodList P as → Expr.GoodList P bs →
      exprListEqGeran (as.map (Expr.mapKeys f)) (bs.map (Expr.mapKeys f)) = exprListEqGeran as bs
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, ha, hb => by
    simp only [Expr.goodList_cons] at ha hb
    simp only [List.map_cons, exprListEqGeran, exprEqGeran_map hf ha.1 hb.1,
      exprListEqGeran_map hf ha.2 hb.2]

theorem AuxClassEntry.equiv_map (hf : InjOn f P) {a b : AuxClassEntry md} (ha : a.Good P)
    (hb : b.Good P) : (a.mapKeys f).equiv (b.mapKeys f) = a.equiv b := by
  simp only [AuxClassEntry.equiv, mapKeys_ind, mapKeys_lvls, mapKeys_ds,
    Key.map_beq hf ha.1 hb.1, exprListEqGeran_map hf ha.2 hb.2]

theorem GoodList.getElem? {l : List (Expr md)} (hl : Expr.GoodList P l) {i : Nat} {r : Expr md}
    (h : l[i]? = some r) : r.Good P :=
  hl r (List.mem_of_getElem? h)

end Ix.Kernel
