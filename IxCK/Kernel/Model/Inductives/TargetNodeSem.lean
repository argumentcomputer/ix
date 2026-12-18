module

public import IxCK.Kernel.Model.Inductives.PosDerivNodes
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Model.Rules.Inputs
import IxCK.Kernel.Model.Inductives.PosDerivTie
public import IxCK.Kernel.Model.Inductives.TargetNodeCover
import IxCK.Kernel.Model.Inductives.LfpCover
import IxCK.Kernel.Verify.Inductives.PosAnn

public section

/-!
# Every listed node's key is READ, at the constructors' model

The node-semantics induction (`posD_nodeSem`, `PosDerivNodes.lean`) runs at
the formers' model `mk` (the derivation's environment `envI`) from a member
constructor's own reading — its crest, framed, read and graded in the
block's hole context (`blockCtorCrest`: the datum's reading fact at the
canonical crest the walk's term is up to erasure, `blockWalkCtx`'s U2
grading).  Every node of the constructor's forest then has its key's
parameters read at the depth of the frames it is derived under
(`memberCtor_nodesSem`); lifted to the depth of its occurrence and moved to
the constructors' model `mpC`/`envC` (`FormersModelAt`'s transport — the
constructors' conses keep every lookup), that is `NodeListFacts.sp`.
-/

namespace Ix.Kernel.Model

open Ix.Kernel (NestCtorNf)

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal CheckM NestCtx NestHole BlockParts
  BlockShape instPisWith nestHoles openPisAtFvars fueledOps PosTree PosNodeOk)

universe w

variable {V : Type w} [SetTheory V] {μ : Ix.Kernel.CheckMode}

/-! ## A member constructor's crest, read in the hole context -/

/-- **A member constructor's crest in its hole context** (`blockCtorHoleCtx`
without the normal form): framed, in the context, read and graded. -/
theorem blockCtorCrest_ops {R : NestCtorNf md → Prop} {env : (Env md)} {m : EnvModel V env} {ψ : LevelParam → Nat}
    (hin : ∀ ψ, Rules.RulesInputs V m ψ) {O : RulesOps md}
    {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts m d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    {c j : Nat} {cA : (ConstantVal md) × Nat} (hcj : (d.ctorsM c)[j]? = some cA)
    (hCf : cA.1.type.hasFvar = false) (hCb : cA.1.type.looseBVarsBounded 0 = true)
    {crest : (Expr md)}
    (hcrest : Ix.Kernel.nestCrest (p.nestCtx fvsP env.find?).names (p.lps.map .param) fvsP holes
      cA.1.type = some crest)
    {ty : (Expr md)} (hinf : O.ops.inferType env
      ((p.nestCtx fvsP env.find?).hiAt 0) crest = .ok ty)
    {tyN : (Expr md)} {ksD : List Ix.Kernel.NestFieldKind} {ts : List (PosTree md)}
    (hd : Ix.Kernel.MemberCtorD (Ix.Kernel.opsJ O.ops) env (p.nestCtx fvsP env.find?) R
      cA.2 crest ksD tyN ts) :
    ∃ ca, (p.nestCtx fvsP env.find?).hiAt 0 = d.nP + d.k ∧
      Rules.Frame (d.nP + d.k) crest ∧
      CtxOkP m ψ (d.nP + d.k) (d.holeCtx ψ).reverse crest ∧
      denoteMeta m.acval env ψ (d.nP + d.k) crest = some ca ∧
      Rules.Graded V (d.holeCtx ψ).reverse ca := by
  have hcN : (p.nestCtx fvsP env.find?).names = d.memberNames := hnames
  have hcP : (p.nestCtx fvsP env.find?).nP = d.nP := hnP
  have hcL : (p.nestCtx fvsP env.find?).lps = lps := hlps
  have hcPar : (p.nestCtx fvsP env.find?).params = fvsP := rfl
  have hlenF : fvsP.length = d.nP := by
    rw [← hnP]; exact Ix.Kernel.Verify.openPisAtFvars_length _ hop0
  have hidxF := Ix.Kernel.openPisAtFvars_index _ _ _ hop0
  obtain ⟨-, A, hA, hR⟩ := (hcore.2.1 c j cA hcj).2
  obtain ⟨ab, -, hAr, -, -, -, -, -, -⟩ := hR ψ
  obtain ⟨A', hA', herased⟩ := canonCrest_of_walk (ctx := p.nestCtx fvsP env.find?)
    (fun i x hx => by rw [hcPar] at hx; simpa using hidxF i x hx)
    (by rw [hcPar, hlenF, hcP])
    (fun t x hx => by
      have ht : t < (p.nestCtx fvsP env.find?).names.length := by
        rw [← nestHoles_length hholes]; exact (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨cv, caps, ty', -, -, hget⟩ := nestHoles_getElem? hholes ht
      rw [hget] at hx
      exact ⟨_, (Option.some.inj hx).symm⟩)
    hcrest
  rw [hcN, hcL, hcP, hA] at hA'
  obtain rfl := Option.some.inj hA'
  have hca := hAr
  rw [← denoteMeta_erasedEq herased] at hca
  obtain ⟨-, -, -, hhi, -, -, -, -, -, hfr, hCP, hgr, -⟩ :=
    blockWalkCtx (O := O) hin hN hcore.1 (fun t ht ρ h => hcore.2.2.2 t ht ψ ρ h) hnames hnP hk hcv0 hop0
      hholes hCf hCb hcrest hinf hd hca
  exact ⟨_, hhi, hfr, hCP, hca, hgr⟩

/-- **A member constructor's crest in its hole context**, at the kernel's fueled runs. -/
theorem blockCtorCrest {R : NestCtorNf md → Prop} {env : (Env md)} {m : EnvModel V env} {ψ : LevelParam → Nat}
    (hin : ∀ ψ, Rules.RulesInputs V m ψ) {F : Nat}
    {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts m d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    {c j : Nat} {cA : (ConstantVal md) × Nat} (hcj : (d.ctorsM c)[j]? = some cA)
    (hCf : cA.1.type.hasFvar = false) (hCb : cA.1.type.looseBVarsBounded 0 = true)
    {crest : (Expr md)}
    (hcrest : Ix.Kernel.nestCrest (p.nestCtx fvsP env.find?).names (p.lps.map .param) fvsP holes
      cA.1.type = some crest)
    {ty : (Expr md)} (hinf : Ix.Kernel.inferTypeCore .verified env F
      ((p.nestCtx fvsP env.find?).hiAt 0) crest = .ok ty)
    {tyN : (Expr md)} {ksD : List Ix.Kernel.NestFieldKind} {ts : List (PosTree md)}
    (hd : Ix.Kernel.MemberCtorD (runJ .verified F) env (p.nestCtx fvsP env.find?) R
      cA.2 crest ksD tyN ts) :
    ∃ ca, (p.nestCtx fvsP env.find?).hiAt 0 = d.nP + d.k ∧
      Rules.Frame (d.nP + d.k) crest ∧
      CtxOkP m ψ (d.nP + d.k) (d.holeCtx ψ).reverse crest ∧
      denoteMeta m.acval env ψ (d.nP + d.k) crest = some ca ∧
      Rules.Graded V (d.holeCtx ψ).reverse ca :=
  blockCtorCrest_ops (O := runOps F) hin hN hcore hnames hlps hnP hk hcv0 hop0 hholes hcj hCf hCb hcrest hinf hd

/-- **Every node of a member constructor's derivation is read in its stack
context**, at the formers' model: `posD_nodeSem` from the constructor's
crest (`blockCtorCrest`). -/
theorem memberCtor_nodesSem_ops {R : NestCtorNf md → Prop} {μ : Ix.Kernel.CheckMode} {env : (Env md)} (mk : EnvModelM V μ env)
    {O : RulesOps md} {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mk.base2 d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    (hcov : ContCover mk (p.nestCtx fvsP env.find?))
    {c j : Nat} {cA : (ConstantVal md) × Nat} (hcj : (d.ctorsM c)[j]? = some cA)
    (hCf : cA.1.type.hasFvar = false) (hCb : cA.1.type.looseBVarsBounded 0 = true)
    {crest : (Expr md)}
    (hcrest : Ix.Kernel.nestCrest (p.nestCtx fvsP env.find?).names (p.lps.map .param) fvsP holes
      cA.1.type = some crest)
    {ty : (Expr md)} (hinf : O.ops.inferType env
      ((p.nestCtx fvsP env.find?).hiAt 0) crest = .ok ty)
    {tyN : (Expr md)} {ksD : List Ix.Kernel.NestFieldKind} {ts : List (PosTree md)}
    (hd : Ix.Kernel.MemberCtorD (Ix.Kernel.opsJ O.ops) env (p.nestCtx fvsP env.find?) R
      cA.2 crest ksD tyN ts) (ψ : LevelParam → Nat) :
    NodesSem mk.base2 ψ (p.nestCtx fvsP env.find?) (d.holeCtx ψ).reverse ts := by
  obtain ⟨ca, hhi, hfr, hCP, hca, hgr⟩ := blockCtorCrest_ops (ψ := ψ) (fun ψ => Rules.RulesInputs.ofSem mk ψ) hN hcore
    hnames hlps hnP hk hcv0 hop0 hholes hcj hCf hCb hcrest hinf hd
  obtain ⟨nds, cur, hD, -⟩ := hd
  have hΔ0 : ((d.holeCtx ψ).reverse).length = (p.nestCtx fvsP env.find?).hiAt 0 := by
    rw [hhi]; exact hCP.1
  have h := posD_nodeSem (φ := ψ) (O := O) mk (fun ψ => Rules.RulesInputs.ofSem mk ψ) hcov hΔ0 hD
  rw [← hhi] at hfr hCP hca
  exact h (by simp) (by rw [Nat.add_zero]; exact hfr) (by rw [Nat.add_zero]; exact hCP)
    (by rw [Nat.add_zero]; exact hca) hgr (by simp [stackCtx_nil])

/-- **Every node of a member constructor's derivation is read in its stack
context**, at the kernel's fueled runs. -/
theorem memberCtor_nodesSem {R : NestCtorNf md → Prop} {μ : Ix.Kernel.CheckMode} {env : (Env md)} (mk : EnvModelM V μ env)
    {F : Nat} {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mk.base2 d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    (hcov : ContCover mk (p.nestCtx fvsP env.find?))
    {c j : Nat} {cA : (ConstantVal md) × Nat} (hcj : (d.ctorsM c)[j]? = some cA)
    (hCf : cA.1.type.hasFvar = false) (hCb : cA.1.type.looseBVarsBounded 0 = true)
    {crest : (Expr md)}
    (hcrest : Ix.Kernel.nestCrest (p.nestCtx fvsP env.find?).names (p.lps.map .param) fvsP holes
      cA.1.type = some crest)
    {ty : (Expr md)} (hinf : Ix.Kernel.inferTypeCore .verified env F
      ((p.nestCtx fvsP env.find?).hiAt 0) crest = .ok ty)
    {tyN : (Expr md)} {ksD : List Ix.Kernel.NestFieldKind} {ts : List (PosTree md)}
    (hd : Ix.Kernel.MemberCtorD (runJ .verified F) env (p.nestCtx fvsP env.find?) R
      cA.2 crest ksD tyN ts) (ψ : LevelParam → Nat) :
    NodesSem mk.base2 ψ (p.nestCtx fvsP env.find?) (d.holeCtx ψ).reverse ts :=
  memberCtor_nodesSem_ops (O := runOps F) mk hN hcore hnames hlps hnP hk hcv0 hop0 hholes hcov hcj hCf hCb hcrest
    hinf hd ψ

/-- **Every node of a seed's derivation is read in its stack context**, at
the formers' model: `posD_nodeSem` from the seed's parameters, in the hole
context by their leaves (`blockHoleCtx_canon`). -/
theorem seed_nodesSem_ops {R : NestCtorNf md → Prop} {μ : Ix.Kernel.CheckMode} {env : (Env md)} (mk : EnvModelM V μ env)
    {O : RulesOps md} {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mk.base2 d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    (hcov : ContCover mk (p.nestCtx fvsP env.find?))
    {key : (Ix.Kernel.NestKey md)} {ts : List (PosTree md)}
    (hd : Ix.Kernel.PosD (Ix.Kernel.opsJ O.ops) env (p.nestCtx fvsP env.find?) R
      (.seed key) ts) (ψ : LevelParam → Nat) :
    NodesSem mk.base2 ψ (p.nestCtx fvsP env.find?) (d.holeCtx ψ).reverse ts := by
  have hcanon := blockHoleCtx_canon (ψ := ψ) hN hcore.1 (fun t ht ρ h => hcore.2.2.2 t ht ψ ρ h)
    hnames hnP hk hcv0 hop0 hholes
  have hhi : (p.nestCtx fvsP env.find?).hiAt 0 = d.nP + d.k := by
    simp only [Ix.Kernel.NestCtx.hiAt, Ix.Kernel.BlockParts.nestCtx, hnames, hnP, hk, Nat.add_zero]
  have hΔ0 : ((d.holeCtx ψ).reverse).length = (p.nestCtx fvsP env.find?).hiAt 0 := by
    rw [hhi]; exact (hcanon (.sort .zero) (by simp [Expr.fvarLeaves])).1.1
  have hleaf := Ix.Kernel.posD_seed_leaves hd
  refine posD_nodeSem (O := O) mk (fun ψ => Rules.RulesInputs.ofSem mk ψ) hcov hΔ0 hd fun x hx => ?_
  rw [hhi]
  have h := hcanon x (hleaf x hx holes hholes)
  exact ⟨h.1, h.2.1⟩

/-- **Every node of a seed's derivation is read in its stack context**, at the
kernel's fueled runs. -/
theorem seed_nodesSem {R : NestCtorNf md → Prop} {μ : Ix.Kernel.CheckMode} {env : (Env md)} (mk : EnvModelM V μ env)
    {F : Nat} {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mk.base2 d lps cvTas p₁ isRec)
    {p : (BlockParts md)} (hnames : p.memberNames = d.memberNames)
    (hnP : p.nP = d.nP) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    (hcov : ContCover mk (p.nestCtx fvsP env.find?))
    {key : (Ix.Kernel.NestKey md)} {ts : List (PosTree md)}
    (hd : Ix.Kernel.PosD (runJ .verified F) env (p.nestCtx fvsP env.find?) R
      (.seed key) ts) (ψ : LevelParam → Nat) :
    NodesSem mk.base2 ψ (p.nestCtx fvsP env.find?) (d.holeCtx ψ).reverse ts :=
  seed_nodesSem_ops (O := runOps F) mk hN hcore hnames hnP hk hcv0 hop0 hholes hcov hd ψ

/-! ## Forests: kids and parents -/

theorem PosTree.nodes_kid : ∀ (n : Nat) (r : (PosTree md)), r.height ≤ n → ∀ {t k : (PosTree md)},
    t ∈ r.nodes → k ∈ t.kids → k ∈ r.nodes
  | 0, r, hh, _, _, _, _ => by
    cases r with
    | node occ anc key grp kids => simp [PosTree.height] at hh
  | n + 1, r, hh, t, k, ht, hk => by
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_of_mem hk))
    · obtain ⟨r', hr', htr'⟩ := PosTree.mem_forest_iff.mp ht
      have := PosTree.height_kid hr'
      have h' := PosTree.nodes_kid n r' (by omega) htr' hk
      exact PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_iff.mpr ⟨r', hr', h'⟩))

/-- A kid of a forest's node is a node of the forest. -/
theorem PosTree.mem_forest_kid {ts : List (PosTree md)} {t k : (PosTree md)} (ht : t ∈ PosTree.forest ts)
    (hk : k ∈ t.kids) : k ∈ PosTree.forest ts := by
  obtain ⟨r, hr, htr⟩ := PosTree.mem_forest_iff.mp ht
  exact PosTree.mem_forest_iff.mpr ⟨r, hr, PosTree.nodes_kid r.height r (Nat.le_refl _) htr hk⟩

/-- A reached node is a node of the forest. -/
theorem PosTree.mem_forest_of_reached {ts : List (PosTree md)} {t : (PosTree md)}
    (h : PosTree.Reached ts t) : t ∈ PosTree.forest ts := by
  induction h with
  | root hr => exact PosTree.mem_forest_of_mem hr
  | kid _ hk ih => exact PosTree.mem_forest_kid ih hk

theorem PosTree.nodes_parent : ∀ (n : Nat) (r : (PosTree md)), r.height ≤ n → ∀ {t : (PosTree md)},
    t ∈ r.nodes → t = r ∨ ∃ p ∈ r.nodes, t ∈ p.kids
  | 0, r, hh, _, _ => by
    cases r with
    | node occ anc key grp kids => simp [PosTree.height] at hh
  | n + 1, r, hh, t, ht => by
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact Or.inl rfl
    · obtain ⟨r', hr', htr'⟩ := PosTree.mem_forest_iff.mp ht
      have := PosTree.height_kid hr'
      refine Or.inr ?_
      rcases PosTree.nodes_parent n r' (by omega) htr' with rfl | ⟨p, hp, htp⟩
      · exact ⟨r, PosTree.mem_nodes.mpr (Or.inl rfl), hr'⟩
      · exact ⟨p, PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_iff.mpr ⟨r', hr', hp⟩)), htp⟩

/-- A node of a forest is a root or a kid of a node of the forest. -/
theorem PosTree.forest_parent {ts : List (PosTree md)} {t : (PosTree md)} (ht : t ∈ PosTree.forest ts) :
    t ∈ ts ∨ ∃ p ∈ PosTree.forest ts, t ∈ p.kids := by
  obtain ⟨r, hr, htr⟩ := PosTree.mem_forest_iff.mp ht
  rcases PosTree.nodes_parent r.height r (Nat.le_refl _) htr with rfl | ⟨p, hp, htp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨p, PosTree.mem_forest_iff.mpr ⟨r, hr, hp⟩, htp⟩


/-! ## The node list: the forests of the chosen constructors' derivations -/

/-- **Every member constructor's walk, its forest listed**: at the walk's
context (the first former's parameter openers
`fvsP`), every member constructor has a derivation (`MemberCtorD`) at its
recorded normal form, typed at the hole context, whose forest is among the
listed nodes `ns` — the calls' landing at node `0` reads a container
field's node there — and whose entry (the root frame's, at the block's
own levels and parameters) is recorded in the table `tbl`; the walks at the
operations `O`. -/
@[expose] def MemberForestsAt (O : RulesOps md) (envI : (Env md)) (pp : (BlockParts md)) (cvTasR : List (ConstantVal md))
    (ctorsAsR : List (List ((ConstantVal md) × Nat))) (nfsR : List (List (Expr md))) (fvsP : List (Expr md))
    (tbl : List (Ix.Kernel.NestCtorNf md)) (ns : List (PosTree md)) : Prop :=
  ∃ cvTa0 rest holes, cvTasR.head? = some cvTa0 ∧
    Ix.Kernel.openPisAtFvars pp.nP cvTa0.type 0 = some (fvsP, rest) ∧
    Ix.Kernel.nestHoles (pp.nestCtx fvsP envI.find?) = some holes ∧
    ∀ (m : Nat) (cs : List ((ConstantVal md) × Nat)), ctorsAsR[m]? = some cs →
      ∀ (j : Nat) (cA : (ConstantVal md) × Nat), cs[j]? = some cA → ∃ crest ks ts,
        Ix.Kernel.nestCrest (pp.nestCtx fvsP envI.find?).names (pp.lps.map .param) fvsP holes
          cA.1.type = some crest ∧
        Ix.Kernel.MemberCtorD (Ix.Kernel.opsJ O.ops) envI (pp.nestCtx fvsP envI.find?) (· ∈ tbl)
          cA.2 crest ks ((nfsR.getD m []).getD j default) ts ∧
        (∃ ty, O.ops.inferType envI
          ((pp.nestCtx fvsP envI.find?).hiAt 0) crest = .ok ty) ∧
        (∀ u ∈ PosTree.forest ts, u ∈ ns) ∧
        (⟨cA.1.name, (pp.nestCtx fvsP envI.find?).lps.map .param,
          (pp.nestCtx fvsP envI.find?).params,
          ((nfsR.getD m []).getD j default).replaceFVars
            (Ix.Kernel.nestHoleImg (pp.nestCtx fvsP envI.find?) [])⟩ :
          (Ix.Kernel.NestCtorNf md)) ∈ tbl

/-- **Every member constructor's walk, its forest listed**, at the kernel's fueled runs. -/
abbrev MemberForests (F : Nat) (envI : (Env md)) (pp : (BlockParts md)) (cvTasR : List (ConstantVal md))
    (ctorsAsR : List (List ((ConstantVal md) × Nat))) (nfsR : List (List (Expr md))) (fvsP : List (Expr md))
    (tbl : List (Ix.Kernel.NestCtorNf md)) (ns : List (PosTree md)) : Prop :=
  MemberForestsAt (runOps F) envI pp cvTasR ctorsAsR nfsR fvsP tbl ns

/-- **Parent pointers of a node list**: every
entry occurring at a frame has an earlier parent entry having it as a kid,
and every kid of an entry has an entry whose parent pointer is it — each
OCCURRENCE of a node knows its parent occurrence (`PosTree.annF`). -/
@[expose] def ParentPtrs (ns : List (PosTree md)) (par : Nat → Nat) : Prop :=
  (∀ b, 0 < b → b ≤ ns.length → (ns.getD (b - 1) default).occ ≠ [] →
    0 < par b ∧ par b < b ∧ ns.getD (b - 1) default ∈ (ns.getD (par b - 1) default).kids) ∧
  (∀ b, 0 < b → b ≤ ns.length → ∀ k ∈ (ns.getD (b - 1) default).kids,
    ∃ b', 0 < b' ∧ b' ≤ ns.length ∧ ns.getD (b' - 1) default = k ∧ par b' = b)

/-! ## Readings across the constructors' conses -/

/-- A spine read at one model is read at another that reads every term alike. -/
theorem DenoteMetaSpine.transport {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm}
    {env₁ env₂ : (Env md)} {φ : LevelParam → Nat} {d : Nat}
    (h : ∀ (e : (Expr md)) {ea : AnnotTerm}, denoteMeta acval₁ env₁ φ d e = some ea →
      denoteMeta acval₂ env₂ φ d e = some ea) :
    ∀ {as : List (Expr md)} {vs : List AnnotTerm}, DenoteMetaSpine acval₁ env₁ φ d as vs →
      DenoteMetaSpine acval₂ env₂ φ d as vs
  | _, _, .nil => .nil
  | _, _, .cons ha hs => .cons (h _ ha) (DenoteMetaSpine.transport h hs)

/-- **A node's key read at its occurrence**: its parameters read where its
frame is derived (`NodeSemAt`), lifted to its occurrence's depth. -/
theorem nodeSem_spOcc {env : (Env md)} {m : EnvModel V env} {φ : LevelParam → Nat} {ctx : (NestCtx md)}
    {Δ0 : List AnnotTerm} {J : Judgements md} {R : NestCtorNf md → Prop} {t : (PosTree md)}
    (hok : PosNodeOk J env ctx R t) (hsem : NodeSemAt m φ ctx Δ0 t) :
    ∃ dsa, DenoteMetaSpine m.acval env φ (ctx.hiAt t.occ.length) t.key.ds dsa := by
  obtain ⟨⟨dsa, hdsa⟩, -, -⟩ := hsem
  obtain ⟨-, -, -, -, hws, hanc⟩ := hok
  rcases hanc with ⟨hao, -⟩ | ⟨han, hds⟩
  · rw [← hao]; exact ⟨dsa, hdsa⟩
  · rw [han] at hdsa
    exact ⟨_, DenoteMetaSpine.lift (m := m) (by simp only [NestCtx.hiAt]; omega)
      (fun x hx => (hds x hx).2) hdsa⟩

end Ix.Kernel.Model
