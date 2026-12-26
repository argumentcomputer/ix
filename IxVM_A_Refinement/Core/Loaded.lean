import IxVM_A_Refinement.Core.Rep
import Ix.IxVM_A.V05
import IxCK.Ixon.Codec

/-! # Loaded constants: IxVM's `KConstantInfo` and the kernel's `ConstantInfo`

`CIRep κ h v ci`: the value `v` (a `KernelTypes::KConstantInfo`, as `*(Ingress::get_ci(a))`
loads it) represents the kernel constant `ci`, for all eight IxVM kinds:

| IxVM | kernel | related |
|---|---|---|
| `Axiom(nl, ty, unsafe)` | `axiomInfo cv` | level count, type |
| `Opaque(nl, ty, value, unsafe)` | `axiomInfo cv` (the kernel stores an opaque as an axiom) | level count, type |
| `Defn(nl, ty, value, safety, hint)` | `defnInfo cv V hint'` | level count, type, value |
| `Thm(nl, ty, value)` | `thmInfo cv V` | level count, type, value |
| `Quot(nl, ty, kind)` | the pinned quotient constant of that kind | level count, type, kind |
| `Induct(nl, ty, np, ni, nc, unsafe, block, idx)` | `indInfo cv caps` | level count, type |
| `Ctor(nl, ty, block, ind, cidx, np, nf, unsafe)` | `ctorInfo cv nP nF` | level count, type, `np`, `nf` |
| `Rec(nl, ty, np, ni, nm, nmi, rules, k, unsafe, block, idx)` | `recInfo cv mI rP rules'` | level count, type, the two sums, the rules one for one |

A constant's level parameters are related positionally: IxVM's `Param(i)` is the constant's `i`-th
level parameter (`posOf`). The kernel reader writes `List.range nl`, except for a large
eliminator, whose parameters are `nl - 1 :: List.range (nl - 1)` (`Reader.recLps`). Types, values and rule right-hand sides are closed terms (`TmC`). The kernel's
install-computed data (an inductive's capabilities, a rule's constructor key, firing mode,
parameter count and flags, a definition's hint) are not read off IxVM's value: where the
core needs them they are environment facts (`Ctx.lean`, `EnvFacts`). -/

namespace IxVM.Refinement.Core

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List

/-! ## Projection-record addresses -/

/-- The address of a projection record with empty tables (`info` a projection). IxVM computes
these (`Ingress::projection_addr`, `KernelDefEq::compute_iprj_addr`,
`KernelCheck::projection_addr_ctor`) by serializing and hashing the record. -/
def projAddr (info : Ixon.ConstantInfo) : _root_.Address :=
  IxVM.V05.blake3 (Ixon.serConstant ⟨info, #[], #[], #[], #[]⟩)

/-- The inductive-projection record of member `i` of the block `b`. -/
def iprjAddr (b : _root_.Address) (i : Nat) : _root_.Address :=
  projAddr (.iPrj ⟨i.toUInt64, b⟩)

/-- The constructor-projection record of constructor `j` of member `i` of the block `b`. -/
def cprjAddr (b : _root_.Address) (i j : Nat) : _root_.Address :=
  projAddr (.cPrj ⟨i.toUInt64, j.toUInt64, b⟩)

/-- The recursor-projection record of member `i` of the block `b`. -/
def rprjAddr (b : _root_.Address) (i : Nat) : _root_.Address :=
  projAddr (.rPrj ⟨i.toUInt64, b⟩)

/-- The definition-projection record of member `i` of the block `b`. -/
def dprjAddr (b : _root_.Address) (i : Nat) : _root_.Address :=
  projAddr (.dPrj ⟨i.toUInt64, b⟩)

/-- The address of a projection record has 32 bytes: it is a hash. -/
theorem projAddr_size (info : Ixon.ConstantInfo) : (projAddr info).hash.size = 32 :=
  IxVM.V05.blake3_size _

/-- The address of a projection record is no marker. -/
theorem projAddr_not_marker (info : Ixon.ConstantInfo) : ¬ IsProjMarker (projAddr info) :=
  not_isProjMarker_of_size (projAddr_size info)

theorem iprjAddr_not_marker (b : _root_.Address) (i : Nat) : ¬ IsProjMarker (iprjAddr b i) :=
  projAddr_not_marker _

theorem cprjAddr_not_marker (b : _root_.Address) (i j : Nat) :
    ¬ IsProjMarker (cprjAddr b i j) :=
  projAddr_not_marker _

/-- The positional levels `param 0, …, param (n-1)` for the parameters `ps`. -/
def posLevels (ps : List Ix.Kernel.LevelParam) : List KLevel :=
  (List.range ps.length).map Ix.Kernel.Level.param

/-- **A stored term with its constant's level parameters renamed to positions**: the `i`-th
parameter of `ps` becomes `param i`, as IxVM numbers universe variables. The identity when
`ps = List.range n`. -/
def posOf (ps : List Ix.Kernel.LevelParam) (e : KExpr) : KExpr :=
  e.instantiateLevelParams ps (posLevels ps)

/-! ## The relation -/

/-- **A constant's level count and type**: `nl` is the number of its level parameters, below
`2^32` (the decoders' bound on level counts), the parameters are the positions `0, …, nl - 1` in
some order (the reader numbers them `List.range nl`, or `nl - 1 :: List.range (nl - 1)` for a
large eliminator, whose motive universe comes first in the record), and `ty` represents its
closed type with the parameters renamed to positions (`posOf`). Instantiating `posOf ps T` at
the positions is then instantiating `T` at `ps`, whatever level parameters `T` mentions. -/
def ValRep (κ : _root_.Address → KKey) (h : Heap F) (nl ty : SourceValue F)
    (cv : Ix.Kernel.ConstantVal .anon) : Prop :=
  nl = .field (cv.levelParams.length : F) ∧ cv.levelParams.length < 4294967296 ∧
    cv.levelParams.Perm (List.range cv.levelParams.length) ∧
    TmC κ h (posOf cv.levelParams cv.type) ty

/-- The level parameters of a represented constant are distinct. -/
theorem ValRep.nodup {κ : _root_.Address → KKey} {h : Heap F} {nl ty : SourceValue F}
    {cv : Ix.Kernel.ConstantVal .anon} (r : ValRep κ h nl ty cv) : cv.levelParams.Nodup :=
  r.2.2.1.nodup_iff.mpr (by simp [List.nodup_range])

/-- **A recursor rule** (`KernelTypes::KRecRule::Mk(cidx, nfields, rhs)`, the `j`-th of its
list): its constructor index is its position, its field count and closed right-hand side are
the kernel rule's. The rule's constructor key is an environment fact (`EnvFacts.recRules`). -/
def RuleRep (κ : _root_.Address → KKey) (h : Heap F) (ps : List Ix.Kernel.LevelParam) (j : Nat)
    (v : SourceValue F) (rl : Ix.Kernel.RecRule .anon) : Prop :=
  ∃ rhs, v = .construct krrEnum "Mk" [.field (j : F), .field (rl.nfields : F), rhs] ∧
    rl.nfields < 72057594037927936 ∧ TmC κ h (posOf ps rl.rhs) rhs

/-- **The rule list**, one for one from position `j`. -/
inductive RulesRep (κ : _root_.Address → KKey) (h : Heap F) (ps : List Ix.Kernel.LevelParam) :
    Nat → SourceValue F → List (Ix.Kernel.RecRule .anon) → Prop where
  | nil {j addr : Nat} (cell : h[addr]? = some (.construct krrListEnum "Nil" [])) :
      RulesRep κ h ps j (.ptr (.enum krrListEnum) addr) []
  | cons {j addr : Nat} {v rest : SourceValue F} {rl : Ix.Kernel.RecRule .anon}
      {rls : List (Ix.Kernel.RecRule .anon)}
      (cell : h[addr]? = some (.construct krrListEnum "Cons" [v, rest]))
      (hr : RuleRep κ h ps j v rl) (rs : RulesRep κ h ps (j + 1) rest rls) :
      RulesRep κ h ps j (.ptr (.enum krrListEnum) addr) (rl :: rls)

/-- **A quotient constant's kind** (`Ixon::QuotKind`: `Typ`, `Ctor`, `Lift`, `Ind`) and the
pinned quotient constant it reads as (`Ix.Kernel.BasisKind.quotK`): the type former, the
constructor `Quot.mk`, the recursors `Quot.lift` and `Quot.ind`. -/
def QuotKindRep (kind : SourceValue F) (ci : Ix.Kernel.ConstantInfo .anon) : Prop :=
  (kind = .construct "Ixon::QuotKind" "Typ" [] ∧ ∃ cv caps, ci = .indInfo cv caps) ∨
  (kind = .construct "Ixon::QuotKind" "Ctor" [] ∧ ∃ cv nP nF, ci = .ctorInfo cv nP nF) ∨
  (kind = .construct "Ixon::QuotKind" "Lift" [] ∧ ∃ cv mI rP rs, ci = .recInfo cv mI rP rs) ∨
  (kind = .construct "Ixon::QuotKind" "Ind" [] ∧ ∃ cv mI rP rs, ci = .recInfo cv mI rP rs)

/-- **The loaded constant represents the kernel constant** (module docstring's table). -/
inductive CIRep (κ : _root_.Address → KKey) (h : Heap F) :
    SourceValue F → Ix.Kernel.ConstantInfo .anon → Prop where
  | axio {nl ty u : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon}
      (hv : ValRep κ h nl ty cv) :
      CIRep κ h (.construct kciEnum "Axiom" [nl, ty, u]) (.axiomInfo cv)
  | opaq {nl ty val u : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon}
      (hv : ValRep κ h nl ty cv) :
      CIRep κ h (.construct kciEnum "Opaque" [nl, ty, val, u]) (.axiomInfo cv)
  | defn {nl ty val sf hint : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon} {V : KExpr}
      {hn : Ix.Kernel.ReducibilityHint}
      (hv : ValRep κ h nl ty cv) (hV : TmC κ h (posOf cv.levelParams V) val) :
      CIRep κ h (.construct kciEnum "Defn" [nl, ty, val, sf, hint]) (.defnInfo cv V hn)
  | thm {nl ty val : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon} {V : KExpr}
      (hv : ValRep κ h nl ty cv) (hV : TmC κ h (posOf cv.levelParams V) val) :
      CIRep κ h (.construct kciEnum "Thm" [nl, ty, val]) (.thmInfo cv V)
  | quot {nl ty kind : SourceValue F} {ci : Ix.Kernel.ConstantInfo .anon}
      (hv : ValRep κ h nl ty ci.toConstantVal) (hk : QuotKindRep kind ci) :
      CIRep κ h (.construct kciEnum "Quot" [nl, ty, kind]) ci
  | induct {nl ty np ni nc u blk idx : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon}
      {caps : Ix.Kernel.IndCaps .anon}
      (hv : ValRep κ h nl ty cv)
      (hcounts : ∃ nP nI nC : Nat, np = .field (nP : F) ∧ ni = .field (nI : F) ∧ nc = .field (nC : F) ∧
        nP < 72057594037927936 ∧ nI < 72057594037927936 ∧ nC < 72057594037927936)
      (hkey : ∃ (b : Bytes.Address) (i : F), Bytes.RepAddressRef addrTy h b blk ∧ idx = .field i ∧
        cv.name = κ (iprjAddr (ixAddr b) (ZMod.val i))) :
      CIRep κ h (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) (.indInfo cv caps)
  | ctor {nl ty blk ind cidx np nf u : SourceValue F} {cv : Ix.Kernel.ConstantVal .anon}
      {nP nF : Nat}
      (hv : ValRep κ h nl ty cv) (hnp : np = .field (nP : F)) (hnf : nf = .field (nF : F))
      (hcounts : nP < 72057594037927936 ∧ nF < 72057594037927936)
      (hkey : ∃ (b : Bytes.Address) (i j : F), Bytes.RepAddressRef addrTy h b blk ∧ ind = .field i ∧
        cidx = .field j ∧ cv.name = κ (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) :
      CIRep κ h (.construct kciEnum "Ctor" [nl, ty, blk, ind, cidx, np, nf, u]) (.ctorInfo cv nP nF)
  | recr {nl ty np ni nm nmi rules k u blk idx : SourceValue F}
      {cv : Ix.Kernel.ConstantVal .anon} {mI rP : Nat} {rls : List (Ix.Kernel.RecRule .anon)}
      {p i m mi : F}
      (hv : ValRep κ h nl ty cv) (hnp : np = .field p) (hni : ni = .field i) (hnm : nm = .field m)
      (hnmi : nmi = .field mi) (hrP : (rP : F) = p + m + mi) (hmI : (mI : F) = p + m + mi + i)
      (hcounts : rP ≤ mI ∧ mI < 288230376151711744)
      (hrules : RulesRep κ h cv.levelParams 0 rules rls)
      (hk : k = .field 1 → ∃ rl, rls = [rl] ∧ rl.k = true ∧ rl.ctorParams = ZMod.val p)
      (hkey : ∃ (b : Bytes.Address) (i : F), Bytes.RepAddressRef addrTy h b blk ∧ idx = .field i ∧
        (cv.name = κ (ixAddr b) ∨ cv.name = κ (rprjAddr (ixAddr b) (ZMod.val i)))) :
      CIRep κ h (.construct kciEnum "Rec" [nl, ty, np, ni, nm, nmi, rules, k, u, blk, idx])
        (.recInfo cv mI rP rls)

/-- **A pointer to a loaded constant** (`&KernelTypes::KConstantInfo`, what `Ingress::get_ci`
returns) represents `ci`. -/
def CIPtrRep (κ : _root_.Address → KKey) (h : Heap F) (p : SourceValue F)
    (ci : Ix.Kernel.ConstantInfo .anon) : Prop :=
  ∃ v, loadValue h p = .ok v ∧ CIRep κ h v ci

/-! ## Heap monotonicity -/

theorem ValRep.mono {κ : _root_.Address → KKey} {h₁ h₂ : Heap F} {nl ty : SourceValue F}
    {cv : Ix.Kernel.ConstantVal .anon} (ext : Heap.Extends h₁ h₂) (r : ValRep κ h₁ nl ty cv) :
    ValRep κ h₂ nl ty cv :=
  ⟨r.1, r.2.1, r.2.2.1, TmC.mono ext r.2.2.2⟩

theorem RulesRep.mono {κ : _root_.Address → KKey} {h₁ h₂ : Heap F} {ps : List Ix.Kernel.LevelParam}
    {j : Nat} {v : SourceValue F} {rls : List (Ix.Kernel.RecRule .anon)} (ext : Heap.Extends h₁ h₂)
    (r : RulesRep κ h₁ ps j v rls) : RulesRep κ h₂ ps j v rls := by
  induction r with
  | nil cell => exact .nil (ext.getElem?_eq cell)
  | cons cell hr _ ih =>
    obtain ⟨rhs, hv, hn, hrhs⟩ := hr
    exact .cons (ext.getElem?_eq cell) ⟨rhs, hv, hn, TmC.mono ext hrhs⟩ ih

theorem CIRep.mono {κ : _root_.Address → KKey} {h₁ h₂ : Heap F} {v : SourceValue F}
    {ci : Ix.Kernel.ConstantInfo .anon} (ext : Heap.Extends h₁ h₂) (r : CIRep κ h₁ v ci) :
    CIRep κ h₂ v ci := by
  cases r with
  | axio hv => exact .axio (hv.mono ext)
  | opaq hv => exact .opaq (hv.mono ext)
  | defn hv hV => exact .defn (hv.mono ext) (TmC.mono ext hV)
  | thm hv hV => exact .thm (hv.mono ext) (TmC.mono ext hV)
  | quot hv hk => exact .quot (hv.mono ext) hk
  | induct hv hcounts hkey =>
    obtain ⟨b, i, hb, hi, hn⟩ := hkey
    exact .induct (hv.mono ext) hcounts ⟨b, i, Bytes.repAddressRef_heapMono₂ addrTy ext hb, hi, hn⟩
  | ctor hv hnp hnf hcounts hkey =>
    obtain ⟨b, i, j, hb, hi, hj, hn⟩ := hkey
    exact .ctor (hv.mono ext) hnp hnf hcounts ⟨b, i, j, Bytes.repAddressRef_heapMono₂ addrTy ext hb, hi, hj, hn⟩
  | recr hv hnp hni hnm hnmi hrP hmI hcounts hrules hk hkey =>
    obtain ⟨b, i, hb, hi, hn⟩ := hkey
    exact .recr (hv.mono ext) hnp hni hnm hnmi hrP hmI hcounts (hrules.mono ext) hk
      ⟨b, i, Bytes.repAddressRef_heapMono₂ addrTy ext hb, hi, hn⟩

theorem CIPtrRep.mono {κ : _root_.Address → KKey} {h₁ h₂ : Heap F} {p : SourceValue F}
    {ci : Ix.Kernel.ConstantInfo .anon} (ext : Heap.Extends h₁ h₂) (r : CIPtrRep κ h₁ p ci) :
    CIPtrRep κ h₂ p ci :=
  let ⟨v, hl, hr⟩ := r; ⟨v, ext.loadValue_eq hl, hr.mono ext⟩

end IxVM.Refinement.Core
