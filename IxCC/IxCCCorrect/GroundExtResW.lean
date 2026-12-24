import IxCCCorrect.GroundExtRes
import IxCC.Ground.ExtResW
import IxCC.Lam.Erase.Proof.WordArgs

/-!
# Soundness of the data-result grounding gate at word parameters (`IxCCCorrect.GroundExtResW`)

`groundCheckExtRes_sound` with each parameter of kind `none` (`Nat`) or `some w` (a word of width
`w`). The kernel application of the root is to `argKE`: the literal of a `Nat` argument, the
width's `ofNat` applied to the literal of a word argument. In every kernel model that application
denotes, for numbers that fit their widths (`ArgsFitW`), and SrcEval's result on arguments the
gate's argument reading accepts denotes what it denotes. `foArgsExtPB_argValsW`: the arguments
`argValsW` builds and `argKE` are accepted by that reading, when erasure's unboxing check holds at
every listed width.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels Width)
open IxCC.Grounding
open IxCC.Lam.Erase.Proof (argValW argValsW ArgsFitW)

universe w

/-- The kernel term of a machine number at a parameter of kind `t`: its literal for `Nat`, the
width's `ofNat` applied to its literal for a word. -/
def argKE1 (sch : ExtSchemaP) (κ : CId → KKey) : Option Width → Nat → KExpr
  | none, m => litE m
  | some w, m => .app (.const (κ (sch.word w).ofNat) []) (litE m)

/-- The kernel terms of machine numbers at the listed parameter kinds. -/
def argKE (sch : ExtSchemaP) (κ : CId → KKey) : List (Option Width) → List Nat → List KExpr
  | t :: ts, m :: ms => argKE1 sch κ t m :: argKE sch κ ts ms
  | _, _ => []

/-- At `Nat` parameters only, `argKE` is the literals. -/
theorem argKE_nat (sch : ExtSchemaP) (κ : CId → KKey) :
    ∀ ns : List Nat,
      argKE sch κ (List.replicate ns.length none) ns = ns.map fun m => (litE m : KExpr)
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, List.replicate_succ, argKE, argKE1, List.map_cons,
      argKE_nat sch κ ns]

theorem extArgsSlotsOk_paramTy {sch : ExtSchema} {κ : CId → KKey} :
    ∀ (ts : List (Option Width)) (xs : List Value), xs.length = ts.length →
      ExtArgsSlotsOk sch κ ((ts.map paramTy).map FoTyExtP.toGrounding) xs
  | [], [], _ => trivial
  | t :: ts, _ :: xs, h => ⟨by cases t <;> simp [paramTy, FoTyExtP.toGrounding, ExtValSlotsOk],
      extArgsSlotsOk_paramTy ts xs (by simpa using h)⟩

/-- **The arguments' kernel terms denote**, where their types are stored and every listed
width's word facts hold. -/
theorem denotesList_argKE {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {p : Program}
    {sch : ExtSchemaP} {κ : CId → KKey} {S : CId → Prop} {lpsOf : CId → List Nat}
    (M : Model V env) (hacc : NatAccel M) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ (ts : List (Option Width)) (ns : List Nat), ArgsFitW ts ns →
      (∀ t ∈ ts, ExtTypeStored p env sch.toGrounding κ S (paramTy t).toGrounding) →
      (∀ w, some w ∈ ts → WordCanonFacts p env sch.toGrounding κ lpsOf S w) →
      ∃ Ys, DenotesList M.cval env φ ρ (argKE sch κ ts ns) Ys
  | [], ns, _, _, _ => ⟨[], by cases ns <;> exact .nil⟩
  | _ :: _, [], _, _, _ => ⟨[], .nil⟩
  | t :: ts, m :: ms, hfit, hT, hW => by
    have hT' : ∀ t ∈ ts, ExtTypeStored p env sch.toGrounding κ S (paramTy t).toGrounding :=
      fun t ht => hT t (List.mem_cons_of_mem _ ht)
    have hW' : ∀ w, some w ∈ ts → WordCanonFacts p env sch.toGrounding κ lpsOf S w :=
      fun w hw => hW w (List.mem_cons_of_mem _ hw)
    cases t with
    | none =>
      obtain ⟨Ys, hYs⟩ := denotesList_argKE M hacc φ ρ ts ms hfit hT' hW'
      have h0 : NatTypeStored env := hT none (List.mem_cons_self ..)
      exact ⟨_, .cons ((lit_den M (natFacts M h0.1 φ) ρ m _).mpr rfl) hYs⟩
    | some w =>
      obtain ⟨hm, hfit'⟩ := hfit
      obtain ⟨Ys, hYs⟩ := denotesList_argKE M hacc φ ρ ts ms hfit' hT' hW'
      have hSt : ExtTypeStored p env sch.toGrounding κ S (.word w) :=
        hT (some w) (List.mem_cons_self ..)
      have hC := hW w (List.mem_cons_self ..)
      obtain ⟨tk, ta, kThm, kR, kS, hB, -, -, hof⟩ := hC.stored
      exact ⟨_, .cons (word_tow_den M hacc hC.eqBasis hSt hB hof hm φ ρ) hYs⟩

/-- **The root applied to the arguments' kernel terms denotes**, in every model of the
environment, under the root facts on the selected environment, its literal definitions and every
listed width's word facts. -/
theorem rootAppW_denotes {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {p : Program}
    {sch : ExtSchemaP} {κ : CId → KKey} {ann : Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {lpsOf : CId → List Nat} {ts : List (Option Width)} {res : FoTyExt}
    (hR : RootFactsExt p (selEnv p env κ Sl) sch.toGrounding κ ann (· ∈ Sl) root
      ((ts.map paramTy).map FoTyExtP.toGrounding) res)
    (hld : LitDefs (selEnv p env κ Sl))
    (hW : ∀ w, some w ∈ ts →
      WordCanonFacts p (selEnv p env κ Sl) sch.toGrounding κ lpsOf (· ∈ Sl) w)
    (M : Model V env) (ns : List Nat) (hfit : ArgsFitW ts ns)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨ci, hfr, hlr, -⟩ := hR.stored
  rw [← hden, ← hc]
  have hacc := (lawsNoCanon_of_model M' hld).nat_accel
  obtain ⟨Ys, hYs⟩ := denotesList_argKE M' hacc φ ρ ts ns hfit
    (fun t ht => hR.argTypes _ (List.mem_map.2 ⟨paramTy t, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩)) hW
  exact ⟨_, (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl, hYs, rfl⟩⟩

/-- **The data-result grounding gate at word parameters is sound** (`groundCheckExtResW`): when
it accepts root 0 of `src` at the parameter kinds `ts`, at the result type `res` it returns, then
in every kernel model of the admitted environment the root applied to `argKE` denotes on numbers
that fit their widths, and SrcEval's result on arguments the argument reading accepts, read as a
kernel term `eo` at `res`, denotes what the kernel application of the root to those arguments
denotes. -/
theorem groundCheckExtResW_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {ts : List (Option Width)} {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtResW k src ann ts target = .ok sig) :
    sig.1 = ts.map paramTy ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      src.roots.head? = some (target, root) ∧
      extSchemaOf? src (resTermOf src root) = some sch ∧
      keyOf k.acc target = some (κ root) ∧
      (∀ (M : Model V k.acc.env) (ns : List Nat), ArgsFitW ts ns →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X, Denotes M.cval k.acc.env φ ρ
          (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X) ∧
      ∀ (M : Model V k.acc.env) {fuel : Nat} {xs : List Value} {es : List KExpr} {v : Value}
        {eo : KExpr},
        foArgsExtPB src sch κ sig.1 xs es = true →
        IxCC.Src.run src fuel root xs = .ok v →
        foValExtRPB src sch κ sig.2 v eo = true →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
          Denotes M.cval k.acc.env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
          Denotes M.cval k.acc.env φ ρ eo X := by
  unfold groundCheckExtResW at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    next res sch hres hsch =>
      split at h
      next hcanon =>
        split at h
        next hwords =>
          unfold groundCheckExt at h
          rw [hr] at h
          dsimp only at h
          split at h
          · split at h
            · rename_i _ hok
              simp only [Except.ok.injEq] at h
              subst h
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtProdB_sound hok
              subst h7
              rw [rootCheckExtPB_eq] at h1
              have hWC : ∀ w, some w ∈ ts →
                  WordCanonFacts src (selEnv src k.acc.env (keyMap k.rd)
                    (closureOfExt src root (paramSeeds src ts))) sch.toGrounding (keyMap k.rd)
                    (lpsMap k.acc.env (keyMap k.rd))
                    (· ∈ closureOfExt src root (paramSeeds src ts)) w := by
                intro w hw
                have := List.all_eq_true.1 hwords _ hw
                exact wordCanonFacts_of_check (by simpa using this)
              refine ⟨rfl, sch, keyMap k.rd, root, rfl, hsch, by rw [keyOf_eq]; exact h8,
                fun M ns hfit φ ρ => rootAppW_denotes (rootFactsExt_of_check h1)
                  (litDefs_of_check h4) hWC M ns hfit φ ρ, ?_⟩
              intro M fuel xs es v eo hA hrun hO φ ρ X hX
              have hPS := extArgsSlotsOk_paramTy (sch := sch.toGrounding) (κ := keyMap k.rd) ts xs
                (by have := foArgsExtPB_length hA; simpa using this)
              rw [foArgsExtPB_eq] at hA
              have hArgC : ∀ t ∈ (ts.map paramTy).map FoTyExtP.toGrounding,
                  ExtArgCtorOk src (selEnv src k.acc.env (keyMap k.rd)
                    (closureOfExt src root (paramSeeds src ts)))
                    sch.toGrounding (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd))
                    (· ∈ closureOfExt src root (paramSeeds src ts))
                    (fun c ls => Ok src ann c ls ∧
                      (c, ls) ∈ (instWalk src [root] instFuel).getD []) t := by
                intro t ht
                simp only [List.map_map, List.mem_map] at ht
                obtain ⟨t0, ht0, rfl⟩ := ht
                cases t0 with
                | none => trivial
                | some w => exact hWC w ht0
              exact rootSoundExtR_of_check (M := M) h2 h3 h4 h5 h6 h1 hArgC
                (extResCanon_of_check hcanon) hA hPS hrun (foValExtR_of_RPB hO) φ ρ X hX
            · cases h
          · cases h
        next => cases h
      next => cases h
    next => cases h
    next => cases h

/-- **The argument reading accepts `argValsW` and `argKE`** on numbers of the parameters' count
that fit their widths, when erasure's unboxing check holds at every listed width (its pins are
the tower's constructors). -/
theorem foArgsExtPB_argValsW (p : Program) (ch : Src.Relevance.Checked) (sch : ExtSchemaP)
    (κ : CId → KKey) :
    ∀ (ts : List (Option Width)) (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns →
      (∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram p ch).wordUnboxAtB w = true) →
      foArgsExtPB p sch κ (ts.map paramTy) (argValsW p ts ns) (argKE sch κ ts ns) = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | t :: ts, m :: ms, hl, hfit, hu => by
    have hl' : ms.length = ts.length := by simpa using hl
    have hu' : ∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram p ch).wordUnboxAtB w = true :=
      fun w hw => hu w (List.mem_cons_of_mem _ hw)
    cases t with
    | none =>
      simp only [List.map_cons, paramTy, argValsW, argValW, argKE, argKE1, foArgsExtPB,
        foValExtPB, decide_true, Bool.true_and]
      exact foArgsExtPB_argValsW p ch sch κ ts ms hl' hfit hu'
    | some w =>
      obtain ⟨hm, hfit'⟩ := hfit
      obtain ⟨⟨c₁, h₁, -⟩, ⟨c₂, h₂, -⟩, ⟨c₃, h₃, -⟩⟩ :=
        Lam.Erase.Proof.wordUnboxAt_of_B (hu w (List.mem_cons_self ..))
      have h₁' : p.known.wordCtors.lookup w = some c₁ := h₁
      have h₂' : p.known.bitVecOfFin = some c₂ := h₂
      have h₃' : p.known.finMk = some c₃ := h₃
      have hmk : p.mkWord? w m = some (.con c₁ [] [] [.con c₂ [] [.val (.lit w.bits)]
          [.con c₃ [] [.val (.lit w.size)] [.lit m, .irr none [] []]]]) := by
        simp [Src.Program.mkWord?, Src.Program.wordCtor?, h₁', h₂', h₃']
      simp only [List.map_cons, paramTy, argValsW, argValW, hmk, argKE, argKE1, litE,
        foArgsExtPB, foValExtPB, Src.Program.wordCtor?, h₁', h₂', h₃', hm, decide_true,
        Bool.true_and, Bool.and_true]
      exact foArgsExtPB_argValsW p ch sch κ ts ms hl' hfit' hu'

end IxCC.Correct
