import IxCCAiur.Instance
import IxCCAiur.CompiledCert
import IxCCTests.Recheck.Artifacts.Fib
import IxCCTests.Fixtures.K1
import IxCC.Src.Proof.Unfold
import IxCC.Src.Proof.Mono

/-! # The `fib` closure: an accepted claim, read at Lean's `K1.fib`

The instance of `Claim.accepted_nat_backward` and `TypedClaim.typed_accepted_nat_sound`
for the K1 benchmark closure `fixtures/ixon-v4/bench-k1/fib.ixe`
(root `entry : Nat → Nat`, `K1.fib`).

The source program, the configuration and the producer's certificate are the
Lean terms `IxCCTests.Recheck.Artifacts.Fib.{program, cfg, cert}`
(`lake exe gen-recheck-artifacts` writes them from the committed closure and
checks them against it). On them the kernel evaluates:

1. **Front half & source progress** (`summary_fib`, `decision_fib`): `Recheck.runFir`
   accepts, root 0 declares one parameter, there is one export, and the checked
   source passes the shape decision (`Progress.neverStuck_of_checkShape`).
2. **Agreement with Lean's `K1.fib`** (`checkFibSrc_fib`, `fib_src_eval`,
   `obs_nat_eq_K1_fib`): the checked source program evaluates root 0 on every
   `n : Nat` to `.lit (K1.fib n)`, so by clock monotonicity (`Src.run_mono`) any
   `Nat` observation returned by `CheckedProgram` on `[n]` equals `K1.fib n`.
3. **Kernel-verified typed Aiur lowering**
   (`typedLowerSummary_fib`, `fibTypedLowered`, `fibTypedModule`): the kernel
   evaluates `Recheck.runFir`, monovariant `Fir.ShapeInfer.infer`,
   `TypedBackward.natCoreProgram`, and `TypedLower.lowerProgram` (yielding an
   unboxed `Field` return representation for export 0), strictly over pure
   `Nat`/data with zero `ZMod` kernel reduction.

Composing (1)–(3) yields `fib_typed_accepted_eq_K1_fib` and
`fib_typedCert_accepted_eq_K1_fib`: with **no** remaining front-end, shape,
`natCoreProgram`, lowering, coverage, or source-progress hypotheses and **no**
stuck-source escape, any world-checked Goldilocks circuit claim asserting
`Prog::main0(x) = y` implies **`y.val = K1.fib x.val`** (and from any
`CompiledCert.TypedCert` + `checkMemo` acceptance directly, without a separate
world-check hypothesis). The untyped `Fib.accepted` path is also lifted to
`K1.fib` (`accepted_eq_K1_fib`), with `lowerProgram_fib_ok` discharging untyped
lowering in the kernel. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Fib

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Compose IxCC.AiurBackend.Claim
open IxCCTests.Recheck.Artifacts.Fib (program cfg cert)

/-- What the instance needs of the front half's result: the declared
parameter count of root 0 and the number of exports. -/
def summary : Except Recheck.Err Recheck.FrontFir → Option (Option Nat × Nat)
  | .ok f =>
    some ((f.src.roots[0]?).bind (fun r => Recheck.declaredParams f.src r.2),
      f.fir.exports.length)
  | .error _ => none

set_option maxRecDepth 1000000 in
/-- **The kernel's evaluation of the front half on the `fib` closure**: it
accepts, root 0 declares one parameter, and the Fir program has one export. -/
theorem summary_fib : summary (Recheck.runFir cfg program cert) = some (some 1, 1) := by
  decide +kernel

/-- The front half accepts the `fib` closure. -/
theorem runFir_ok : ∃ f, Recheck.runFir cfg program cert = .ok f := by
  cases h : Recheck.runFir cfg program cert with
  | ok f => exact ⟨f, rfl⟩
  | error e =>
    have hs := summary_fib
    rw [h] at hs
    simp [summary] at hs

/-- What the front half made of `fib` has an export 0, and every
one-argument input of root 0 is covered. -/
theorem front {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f) :
    (∃ g, f.fir.exports[0]? = some g) ∧ ∀ x : Nat, f.Covered cert (0, [x]) := by
  have h := summary_fib
  rw [hf] at h
  simp only [summary, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hdecl, hlen⟩ := h
  refine ⟨?_, fun x => Or.inl ?_⟩
  · cases hex : f.fir.exports with
    | nil => rw [hex] at hlen; simp at hlen
    | cons g gs => exact ⟨g, rfl⟩
  · intro addr c hroot n hn
    have hroot' : f.src.roots[0]? = some (addr, c) := hroot
    rw [hroot'] at hdecl
    have h1 : Recheck.declaredParams f.src c = some 1 := hdecl
    have hn1 : n = 1 := Option.some.inj (hn.symm.trans h1)
    subst hn1
    rfl

/-- **`fib`: an accepted claim, read at the source (with the stuck-source
disjunct).** Let `f` be what the front half makes of the `fib` closure, `prog`
its lowering, and `prepared` a prepared Aiur program that passes the world
check for `prog`. If the checker accepts the claim that `Prog::main0` on the
field element `x` returns `Prog::Obj::N(y)`, then SrcEval on root 0 (`entry`)
and the `Nat` argument `x.val` returns, at some clock, a value whose
observation is the `Nat` `y.val`, **or SrcEval is stuck on that input**. -/
theorem accepted_backward {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {x y : G}
    (acc : Accepted prepared 0 [.field x] (.construct objQName "N" [.field y])) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x.val]) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x.val]) k = .stuck := by
  obtain ⟨⟨g, hexp⟩, hcov⟩ := front hf
  exact accepted_nat_backward hf hlow prepared hw hexp (as := [x]) acc (hcov x.val)

/-- **`fib`: an accepted claim, read at the source, under source progress on
the input.** As `accepted_backward`, where SrcEval is stuck at no clock on
`x.val` (`Compose.NeverStuck`, a hypothesis): SrcEval returns a value whose
observation is `y.val`. -/
theorem accepted_sound {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {x y : G}
    (acc : Accepted prepared 0 [.field x] (.construct objQName "N" [.field y]))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (0, [x.val])) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x.val]) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  rcases accepted_backward hf hlow prepared hw acc with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-! ## Without the escape -/

set_option maxRecDepth 1000000 in
/-- **The kernel's evaluation of the decision on the `fib` closure**
(`Instance.decision`): the front half accepts, root 0 declares one parameter,
and its checked source passes the shape decision on the certificate the
untrusted producer proposes. -/
theorem decision_fib : Instance.decision 1 (Recheck.runFir cfg program cert) = true := by
  decide +kernel

/-- **SrcEval is stuck at no clock on `fib`'s root**, on any `Nat` argument. -/
theorem neverStuck {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    (x : Nat) : NeverStuck ⟨f.src, f.checked⟩ (0, [x]) :=
  ((Instance.facts hf decision_fib).2 [x] rfl).2

/-- **`fib`: an accepted claim, read at the source.** Let `f` be what the front
half makes of the `fib` closure, `prog` its lowering, and `prepared` a prepared
Aiur program that passes the world check for `prog`. If the checker accepts
the claim that `Prog::main0` on the field element `x` returns
`Prog::Obj::N(y)`, then SrcEval on root 0 (`entry`) and the `Nat` argument
`x.val` returns, at some clock, a value whose observation is the `Nat`
`y.val`. No disjunct and no progress hypothesis (`decision_fib`). -/
theorem accepted {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {x y : G}
    (acc : Accepted prepared 0 [.field x] (.construct objQName "N" [.field y])) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x.val]) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  Instance.accepted_nat hf decision_fib hlow prepared hw (as := [x]) rfl acc

/-! ## Agreement with Lean's `K1.fib` -/

private theorem drop_append_self {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: xs, ys => drop_append_self xs ys

private theorem take_append_self {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (x :: ·) (take_append_self xs ys)

private theorem eval_var_val {p : Src.Program} {k : Nat} {ls : Src.Levels} {ρ : Src.Env}
    (i : Nat) {v : Src.Value} (h : ρ[i]? = some (.val v)) :
    Src.eval p k ls ρ (.var i) = .ok v := by
  rw [Src.eval_var_of p k ls ρ h, Src.force_val]

private theorem eval_app_irr {p : Src.Program} {k : Nat} {ls : Src.Levels} {ρ : Src.Env}
    {f : Src.Term} (a : Src.Term) {r : Src.Rel} {fv res : Src.Value}
    (hf : Src.eval p k ls ρ f = .ok fv)
    (hr : r.irrAt ls = true)
    (ha : Src.apply p k fv (.val (.irr (some a) ρ ls)) = .ok res) :
    Src.eval p k ls ρ (.app f a .strict r) = .ok res := by
  rw [Src.eval_app, hf, Sem.Result.bind_ok]
  simp only [hr, ↓reduceIte]
  exact ha

private theorem eval_app_strict {p : Src.Program} {k : Nat} {ls : Src.Levels} {ρ : Src.Env}
    {f a : Src.Term} {r : Src.Rel} {fv av res : Src.Value}
    (hf : Src.eval p k ls ρ f = .ok fv)
    (hr : r.irrAt ls = false)
    (ha : Src.eval p k ls ρ a = .ok av)
    (happ : Src.apply p k fv (.val av) = .ok res) :
    Src.eval p k ls ρ (.app f a .strict r) = .ok res := by
  rw [Src.eval_app, hf, Sem.Result.bind_ok]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  rw [ha, Sem.Result.bind_ok]
  exact happ

private theorem eval_app_byName {p : Src.Program} {k : Nat} {ls : Src.Levels} {ρ : Src.Env}
    {f a : Src.Term} {r : Src.Rel} {fv res : Src.Value}
    (hf : Src.eval p k ls ρ f = .ok fv)
    (hr : r.irrAt ls = false)
    (happ : Src.apply p k fv (.name a ρ ls) = .ok res) :
    Src.eval p k ls ρ (.app f a .byName r) = .ok res := by
  rw [Src.eval_app, hf, Sem.Result.bind_ok]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  exact happ

private theorem apply_clo_step {p : Src.Program} {k : Nat}
    {b : Src.Binder} {d body : Src.Term} {ρ : Src.Env} {ls : Src.Levels}
    {s : Src.Slot} {res : Src.Value}
    (hb : b.propWhen.allowsBeta ls = true)
    (he : Src.eval p k ls (s :: ρ) body = .ok res) :
    Src.apply p (k + 1) (.clo b d body ρ ls) s = .ok res := by
  rw [Src.apply_clo]
  simp only [hb, ↓reduceIte, Sem.later_succ]
  exact he

private theorem evalConst_defn_step {p : Src.Program} {k : Nat} {ls : Src.Levels} {c : Src.CId}
    {lv : Nat} {ty body : Src.Term} {res : Src.Value}
    (hres : p.table.resolveOf c = none)
    (hdecl : p.decl? c = some (.defn .defn .safe lv ty body))
    (he : Src.eval p k ls [] body = .ok res) :
    Src.evalConst p (k + 1) ls c = .ok res := by
  rw [Src.evalConst_eq, hres]
  dsimp only
  rw [hdecl]
  exact he

private theorem evalConst_ctor_pap {p : Src.Program} {k : Nat} {ls : Src.Levels} {c : Src.CId}
    {safe : Bool} {lv ind cidx np nf : Nat} {ty : Src.Term}
    (hres : p.table.resolveOf c = none)
    (hdecl : p.decl? c = some (.ctor safe lv ind cidx np nf ty))
    (hpos : np + nf ≠ 0) :
    Src.evalConst p k ls c = .ok (.pap (.ctor c) ls []) := by
  rw [Src.evalConst_eq, hres]
  dsimp only
  rw [hdecl]
  dsimp only
  rw [Src.headValue_eq]
  have har : p.headArity (.ctor c) = np + nf := by
    simp only [Src.Program.headArity, hdecl]
  rw [har]
  simp only [beq_iff_eq, hpos, ↓reduceIte]

private theorem apply_pap_push {p : Src.Program} {k : Nat} {h : Src.Head}
    {ls : Src.Levels} {args : List Src.Slot} {s : Src.Slot}
    (hlt : (args ++ [s]).length < p.headArity h) :
    Src.apply p k (.pap h ls args) s = .ok (.pap h ls (args ++ [s])) := by
  rw [Src.apply_pap]
  have hne : (args ++ [s]).length ≠ p.headArity h := Nat.ne_of_lt hlt
  simp only [beq_iff_eq, hne, hlt, ↓reduceIte]

private theorem apply_pap_fire {p : Src.Program} {k : Nat} {h : Src.Head}
    {ls : Src.Levels} {args : List Src.Slot} {s : Src.Slot} {res : Src.Value}
    (heq : (args ++ [s]).length = p.headArity h)
    (hfire : Src.fire p k h ls (args ++ [s]) = .ok res) :
    Src.apply p k (.pap h ls args) s = .ok res := by
  rw [Src.apply_pap]
  simp only [beq_iff_eq, heq, ↓reduceIte]
  exact hfire

private theorem fire_ctor_val1 {p : Src.Program} {k : Nat} {c : Src.CId}
    {ls : Src.Levels} {ps : List Src.Slot} {v : Src.Value}
    {safe : Bool} {lv ind cidx : Nat} {ty : Src.Term}
    (hdecl : p.decl? c = some (.ctor safe lv ind cidx ps.length 1 ty))
    (hz : some c ≠ p.known.natZero) (hs : some c ≠ p.known.natSucc) :
    Src.fire p k (.ctor c) ls (ps ++ [.val v]) = .ok (.con c ls ps [v]) := by
  rw [Src.fire_ctor, hdecl]
  dsimp only
  rw [drop_append_self, take_append_self,
    Src.forceAll_cons, Src.force_val, Sem.Result.bind_ok,
    Src.forceAll_nil, Sem.Result.bind_ok, Sem.Result.bind_ok]
  simp only [Src.ctorResult, beq_iff_eq, hz, hs, ↓reduceIte]

private theorem projectField_step {p : Src.Program} {s c : Src.CId}
    {safe : Bool} {lv np ni : Nat} {ty : Src.Term}
    {ls : Src.Levels} {ps : List Src.Slot} {v : Src.Value}
    (hdecl : p.decl? s = some (.induct safe lv np ni ty [c])) :
    p.projectField s 0 (.con c ls ps [v]) = .ok v := by
  dsimp only [Src.Program.projectField]
  rw [hdecl]
  simp [Sem.Result.ofOption]

private theorem fire_prim_add {p : Src.Program} {k : Nat} {ls : Src.Levels} {a b : Nat} :
    Src.fire p k (.prim .add) ls [.val (.lit a), .val (.lit b)] = .ok (.lit (a + b)) := by
  rw [Src.fire_prim, Src.forceAll_cons, Src.force_val, Sem.Result.bind_ok,
    Src.forceAll_cons, Src.force_val, Sem.Result.bind_ok,
    Src.forceAll_nil, Sem.Result.bind_ok, Sem.Result.bind_ok, Sem.Result.bind_ok]
  rfl

/-- Calling constant `53` (`K1.fib`) in `p` on literal `n` at clock `k`. -/
private def call53 (p : Src.Program) (k n : Nat) : Sem.Result Src.Value :=
  (Src.evalConst p k [] 53).bind fun fv => Src.apply p k fv (.val (.lit n))

private theorem call53_mono (p : Src.Program) (n : Nat) :
    Sem.ClockMono (fun k => call53 p k n) :=
  Sem.Result.Agrees.clockMono fun k k' hk => by
    simp only [call53]
    exact .bind ((Src.monoAt p k).evalConst k' hk [] 53) fun f _ =>
      (Src.monoAt p k).apply k' hk f (.val (.lit n))

private theorem eval_call53_app {p : Src.Program} {k : Nat} {ρ : Src.Env}
    {e : Src.Term} {r : Src.Rel} {n : Nat} {v : Src.Value}
    (hr : r.irrAt [] = false)
    (he : Src.eval p k [] ρ e = .ok (.lit n))
    (hcall : call53 p k n = .ok v) :
    Src.eval p k [] ρ (.app (.const 53 []) e .strict r) = .ok v := by
  rw [Src.eval_app, Src.eval_const]
  simp only [List.map_nil, hr, Bool.false_eq_true, ↓reduceIte]
  rw [← hcall]
  simp only [call53]
  exact Sem.Result.bind_congr _ fun fv => by rw [he, Sem.Result.bind_ok]

/-! ### Computable syntactic checks on the checked `fib` source program -/

private def isOfNatTerm (v : Nat) : Src.Term → Bool
  | .app (.app (.app (.const 31 [.zero]) _ .strict ra) (.natLit v1) .strict rb)
      (.app (.const 64 []) (.natLit v2) .strict rc) .strict rd =>
    (v1 == v) && (v2 == v) && ra.irrAt [] && !rb.irrAt [] && !rc.irrAt [] && !rd.irrAt []
  | _ => false

private def isHAddTerm : Src.Term → Bool
  | .app (.app (.app (.app (.const 52 [.zero, .zero, .zero]) _ .strict r1)
      _ .strict r2) _ .strict r3)
      (.app (.app (.const 29 [.zero]) _ .strict r29a) (.const 8 []) .strict r29b) .strict r4 =>
    r1.irrAt [] && r2.irrAt [] && r3.irrAt [] && r29a.irrAt [] && !r29b.irrAt [] && !r4.irrAt []
  | _ => false

private def isRoot46Entry : Option (Ixon.Address × Src.CId) → Bool
  | some (_, 46) => true
  | _ => false

private def isRoot46Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _ (.lam b _ (.app (.const 53 []) (.var 0) .strict r))) =>
    b.propWhen.allowsBeta [] && !r.irrAt []
  | _ => false

private def checkRoot46 (p : Src.Program) : Bool :=
  isRoot46Entry p.roots[0]? &&
  (p.table.resolveOf 46).isNone &&
  isRoot46Decl (p.decl? 46)

private def isC31Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _ (.lam b1 _ (.lam b2 _ (.lam b3 _ (.proj 42 0 (.var 0)))))) =>
    b1.propWhen.allowsBeta [0] && b2.propWhen.allowsBeta [0] && b3.propWhen.allowsBeta [0]
  | _ => false

private def checkC31 (p : Src.Program) : Bool :=
  (p.table.resolveOf 31).isNone && isC31Decl (p.decl? 31)

private def isC64Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _
      (.lam b _ (.app (.app (.app (.const 43 [.zero]) _ .strict r1) (.var 0) .strict r2)
        (.var 0) .strict r3))) =>
    b.propWhen.allowsBeta [] && r1.irrAt [] && !r2.irrAt [] && !r3.irrAt []
  | _ => false

private def checkC64 (p : Src.Program) : Bool :=
  (p.table.resolveOf 64).isNone && isC64Decl (p.decl? 64)

private def isInductSingle (c : Src.CId) : Option Src.Decl → Bool
  | some (.induct _ _ _ _ _ [c']) => c' == c
  | _ => false

private def isCtorArity (np nf : Nat) : Option Src.Decl → Bool
  | some (.ctor _ _ _ _ np' nf' _) => (np' == np) && (nf' == nf)
  | _ => false

private def checkC42_43 (p : Src.Program) : Bool :=
  (p.table.resolveOf 43).isNone &&
  isInductSingle 43 (p.decl? 42) &&
  isCtorArity 2 1 (p.decl? 43) &&
  (some 43 != p.known.natZero) && (some 43 != p.known.natSucc)

private def isC52Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _
      (.lam b1 _ (.lam b2 _ (.lam b3 _ (.lam b4 _ (.proj 9 0 (.var 0))))))) =>
    b1.propWhen.allowsBeta [0, 0, 0] && b2.propWhen.allowsBeta [0, 0, 0] &&
    b3.propWhen.allowsBeta [0, 0, 0] && b4.propWhen.allowsBeta [0, 0, 0]
  | _ => false

private def checkC52 (p : Src.Program) : Bool :=
  (p.table.resolveOf 52).isNone && isC52Decl (p.decl? 52)

private def checkC9_10 (p : Src.Program) : Bool :=
  (p.table.resolveOf 10).isNone &&
  isInductSingle 10 (p.decl? 9) &&
  isCtorArity 3 1 (p.decl? 10) &&
  (some 10 != p.known.natZero) && (some 10 != p.known.natSucc)

private def isC29Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _
      (.lam b1 _ (.lam b2 _
        (.app (.app (.app (.app (.const 10 [.var 0, .var 0, .var 0]) _ .strict ra)
          _ .strict rb) _ .strict rc)
          (.lam bx _ (.lam by_ _
            (.app (.app (.app (.app (.const 30 [.var 0]) _ .strict rd)
              (.var 2) .strict re) (.var 1) .strict rf) (.var 0) .strict rg))) .strict rh)))) =>
    b1.propWhen.allowsBeta [0] && b2.propWhen.allowsBeta [0] &&
    bx.propWhen.allowsBeta [0] && by_.propWhen.allowsBeta [0] &&
    ra.irrAt [0] && rb.irrAt [0] && rc.irrAt [0] && !rh.irrAt [0] &&
    rd.irrAt [0] && !re.irrAt [0] && !rf.irrAt [0] && !rg.irrAt [0]
  | _ => false

private def checkC29 (p : Src.Program) : Bool :=
  (p.table.resolveOf 29).isNone && isC29Decl (p.decl? 29)

private def isC30Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _ (.lam b1 _ (.lam b2 _ (.proj 50 0 (.var 0))))) =>
    b1.propWhen.allowsBeta [0] && b2.propWhen.allowsBeta [0]
  | _ => false

private def checkC30 (p : Src.Program) : Bool :=
  (p.table.resolveOf 30).isNone && isC30Decl (p.decl? 30)

private def checkC50_51 (p : Src.Program) : Bool :=
  (p.table.resolveOf 51).isNone &&
  isInductSingle 51 (p.decl? 50) &&
  isCtorArity 1 1 (p.decl? 51) &&
  (some 51 != p.known.natZero) && (some 51 != p.known.natSucc)

private def isC8Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _
      (.app (.app (.const 51 [.zero]) _ .strict r1) (.const 36 []) .strict r2)) =>
    r1.irrAt [] && !r2.irrAt []
  | _ => false

private def isPrimAddRes : Option Src.Resolve → Bool
  | some (.prim .add) => true
  | _ => false

private def checkC8_36 (p : Src.Program) : Bool :=
  (p.table.resolveOf 8).isNone &&
  isPrimAddRes (p.table.resolveOf 36) &&
  isC8Decl (p.decl? 8)

private def isC20Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _ (.const 34 [.succ .zero])) => true
  | _ => false

private def checkC20_34 (p : Src.Program) : Bool :=
  (p.table.resolveOf 20).isNone &&
  (p.table.resolveOf 34).isNone &&
  isC20Decl (p.decl? 20) &&
  isCtorArity 0 0 (p.decl? 34) &&
  (some 34 != p.known.natZero) && (some 34 != p.known.natSucc)

private def isCase37Res : Option Src.Resolve → Bool
  | some (.case 37) => true
  | _ => false

private def isRec37Decl : Option Src.Decl → Bool
  | some (.recr _ _ _ 0 1 2 0 17 _ _) => true
  | _ => false

private def isOrdinaryKind : Option Src.RecKind → Bool
  | some .ordinary => true
  | _ => false

private def checkCases16 (p : Src.Program) : Bool :=
  isCase37Res (p.table.resolveOf 16) &&
  isRec37Decl (p.decl? 37) &&
  isOrdinaryKind (p.table.recKindOf 37) &&
  (some 17 == p.known.nat)

private def isMatch57Decl : Option Src.Decl → Bool
  | some (.defn .defn .safe _ _
      (.lam b1 _ (.lam b2 _ (.lam b3 _ (.lam b4 _ (.lam b5 _
        (.app (.app (.app (.app (.const 16 [.var 0]) _ .strict rm1)
          (.var 3) .strict rn1)
          (.app (.var 2) (.const 20 []) .strict r20a) .byName rh0)
          (.lam bs1 _
            (.app (.app (.app (.app (.const 16 [.var 0]) _ .strict rm2)
              (.var 0) .strict rn2)
              (.app (.var 2) (.const 20 []) .strict r20b) .byName rh1)
              (.lam bs2 _ (.app (.var 2) (.var 0) .strict rh2arg)) .byName rh2))
          .byName rs1))))))) =>
    b1.propWhen.allowsBeta [1] && b2.propWhen.allowsBeta [1] &&
    b3.propWhen.allowsBeta [1] && b4.propWhen.allowsBeta [1] &&
    b5.propWhen.allowsBeta [1] && bs1.propWhen.allowsBeta [1] &&
    bs2.propWhen.allowsBeta [1] &&
    rm1.irrAt [1] && !rn1.irrAt [1] && !r20a.irrAt [1] && !rh0.irrAt [1] && !rs1.irrAt [1] &&
    rm2.irrAt [1] && !rn2.irrAt [1] && !r20b.irrAt [1] && !rh1.irrAt [1] && !rh2.irrAt [1] &&
    !rh2arg.irrAt [1]
  | _ => false

private def checkMatch57 (p : Src.Program) : Bool :=
  (p.table.resolveOf 57).isNone && isMatch57Decl (p.decl? 57)

private def isEqn53Res : Option Src.Resolve → Bool
  | some (.eqn _
      (.lam b53 _
        (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) _ .strict rm)
          (.var 0) .strict rn)
          (.lam b0 _ e0) .strict re0)
          (.lam b1 _ e1) .strict re1)
          (.lam b2 _
            (.app (.app tAdd1 (.app (.const 53 []) (.var 0) .strict rRec1) .strict rA1)
              (.app (.const 53 [])
                (.app (.app tAdd2 (.var 0) .strict rA3) tOne .strict rA4) .strict rRec2)
              .strict rA2)) .strict re2))) =>
    b53.propWhen.allowsBeta [] && b0.propWhen.allowsBeta [] &&
    b1.propWhen.allowsBeta [] && b2.propWhen.allowsBeta [] &&
    rm.irrAt [] && !rn.irrAt [] && !re0.irrAt [] && !re1.irrAt [] && !re2.irrAt [] &&
    isOfNatTerm 0 e0 && isOfNatTerm 1 e1 && isOfNatTerm 1 tOne &&
    isHAddTerm tAdd1 && isHAddTerm tAdd2 &&
    !rRec1.irrAt [] && !rA1.irrAt [] && !rA3.irrAt [] && !rA4.irrAt [] &&
    !rRec2.irrAt [] && !rA2.irrAt []
  | _ => false

private def checkEqn53 (p : Src.Program) : Bool :=
  isEqn53Res (p.table.resolveOf 53)

private def checkFibSrc (p : Src.Program) : Bool :=
  checkRoot46 p &&
  checkC31 p && checkC64 p && checkC42_43 p &&
  checkC52 p && checkC9_10 p && checkC29 p && checkC30 p && checkC50_51 p && checkC8_36 p &&
  checkC20_34 p && checkCases16 p && checkMatch57 p && checkEqn53 p

private def checkFibFront : Except Recheck.Err Recheck.FrontFir → Bool
  | .ok f => checkFibSrc f.src
  | .error _ => false

set_option maxRecDepth 1000000 in
/-- **The kernel's syntactic verification of the `fib` source structure**:
root 0 is `entry` delegating to `fib` (`c53`), and the `OfNat`, `HAdd`,
`PUnit`, `Nat.casesOn`, `fib.match_1`, and `.eqn 53` definitions match the
expected `K1.fib` recurrence. -/
theorem checkFibSrc_fib : checkFibFront (Recheck.runFir cfg program cert) = true := by
  decide +kernel

/-! ### Extraction helpers & SrcEval agreement proof -/

private theorem isOfNatTerm_spec {v : Nat} {t : Src.Term} (h : isOfNatTerm v t = true) :
    ∃ eTy ra rb rc rd,
      t = .app (.app (.app (.const 31 [.zero]) eTy .strict ra) (.natLit v) .strict rb)
        (.app (.const 64 []) (.natLit v) .strict rc) .strict rd ∧
      ra.irrAt [] = true ∧ rb.irrAt [] = false ∧ rc.irrAt [] = false ∧ rd.irrAt [] = false := by
  unfold isOfNatTerm at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := h
    exact ⟨_, _, _, _, _, rfl, h1, h2, h3, h4⟩
  · cases h

private theorem isHAddTerm_spec {t : Src.Term} (h : isHAddTerm t = true) :
    ∃ e1 r1 e2 r2 e3 r3 e29a r29a r29b r4,
      t = .app (.app (.app (.app (.const 52 [.zero, .zero, .zero]) e1 .strict r1)
        e2 .strict r2) e3 .strict r3)
        (.app (.app (.const 29 [.zero]) e29a .strict r29a) (.const 8 []) .strict r29b) .strict r4 ∧
      r1.irrAt [] = true ∧ r2.irrAt [] = true ∧ r3.irrAt [] = true ∧
      r29a.irrAt [] = true ∧ r29b.irrAt [] = false ∧ r4.irrAt [] = false := by
  unfold isHAddTerm at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h1, h2, h3, h4, h5, h6⟩
  · cases h

private theorem isRoot46Entry_spec {o : Option (Ixon.Address × Src.CId)}
    (h : isRoot46Entry o = true) : ∃ a, o = some (a, 46) := by
  unfold isRoot46Entry at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

private theorem isRoot46Decl_spec {od : Option Src.Decl} (h : isRoot46Decl od = true) :
    ∃ lv ty b d r,
      od = some (.defn .defn .safe lv ty
        (.lam b d (.app (.const 53 []) (.var 0) .strict r))) ∧
      b.propWhen.allowsBeta [] = true ∧ r.irrAt [] = false := by
  unfold isRoot46Decl at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨_, _, _, _, _, rfl, h.1, h.2⟩
  · cases h

private theorem isC31Decl_spec {od : Option Src.Decl} (h : isC31Decl od = true) :
    ∃ lv ty b1 d1 b2 d2 b3 d3,
      od = some (.defn .defn .safe lv ty
        (.lam b1 d1 (.lam b2 d2 (.lam b3 d3 (.proj 42 0 (.var 0)))))) ∧
      b1.propWhen.allowsBeta [0] = true ∧
      b2.propWhen.allowsBeta [0] = true ∧
      b3.propWhen.allowsBeta [0] = true := by
  unfold isC31Decl at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc] at h
    exact ⟨_, _, _, _, _, _, _, _, rfl, h.1, h.2.1, h.2.2⟩
  · cases h

private theorem isC64Decl_spec {od : Option Src.Decl} (h : isC64Decl od = true) :
    ∃ lv ty b d eTy r1 r2 r3,
      od = some (.defn .defn .safe lv ty
        (.lam b d (.app (.app (.app (.const 43 [.zero]) eTy .strict r1)
          (.var 0) .strict r2) (.var 0) .strict r3))) ∧
      b.propWhen.allowsBeta [] = true ∧
      r1.irrAt [] = true ∧ r2.irrAt [] = false ∧ r3.irrAt [] = false := by
  unfold isC64Decl at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at h
    exact ⟨_, _, _, _, _, _, _, _, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · cases h

private theorem isInductSingle_spec {c : Src.CId} {od : Option Src.Decl}
    (h : isInductSingle c od = true) :
    ∃ safe lv np ni ty, od = some (.induct safe lv np ni ty [c]) := by
  unfold isInductSingle at h
  split at h
  · simp only [beq_iff_eq] at h
    subst h
    exact ⟨_, _, _, _, _, rfl⟩
  · cases h

private theorem isCtorArity_spec {np nf : Nat} {od : Option Src.Decl}
    (h : isCtorArity np nf od = true) :
    ∃ safe lv ind cidx ty, od = some (.ctor safe lv ind cidx np nf ty) := by
  unfold isCtorArity at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, _, _, rfl⟩
  · cases h

private theorem isC52Decl_spec {od : Option Src.Decl} (h : isC52Decl od = true) :
    ∃ lv ty b1 d1 b2 d2 b3 d3 b4 d4,
      od = some (.defn .defn .safe lv ty
        (.lam b1 d1 (.lam b2 d2 (.lam b3 d3 (.lam b4 d4 (.proj 9 0 (.var 0))))))) ∧
      b1.propWhen.allowsBeta [0, 0, 0] = true ∧
      b2.propWhen.allowsBeta [0, 0, 0] = true ∧
      b3.propWhen.allowsBeta [0, 0, 0] = true ∧
      b4.propWhen.allowsBeta [0, 0, 0] = true := by
  unfold isC52Decl at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc] at h
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · cases h

private theorem isC29Decl_spec {od : Option Src.Decl} (h : isC29Decl od = true) :
    ∃ lv ty b1 d1 b2 d2 e1 ra e2 rb e3 rc bx dx by_ dy e4 rd re rf rg rh,
      od = some (.defn .defn .safe lv ty
        (.lam b1 d1 (.lam b2 d2
          (.app (.app (.app (.app (.const 10 [.var 0, .var 0, .var 0]) e1 .strict ra)
            e2 .strict rb) e3 .strict rc)
            (.lam bx dx (.lam by_ dy
              (.app (.app (.app (.app (.const 30 [.var 0]) e4 .strict rd)
                (.var 2) .strict re) (.var 1) .strict rf) (.var 0) .strict rg)))
            .strict rh)))) ∧
      b1.propWhen.allowsBeta [0] = true ∧ b2.propWhen.allowsBeta [0] = true ∧
      bx.propWhen.allowsBeta [0] = true ∧ by_.propWhen.allowsBeta [0] = true ∧
      ra.irrAt [0] = true ∧ rb.irrAt [0] = true ∧ rc.irrAt [0] = true ∧
      rh.irrAt [0] = false ∧ rd.irrAt [0] = true ∧ re.irrAt [0] = false ∧
      rf.irrAt [0] = false ∧ rg.irrAt [0] = false := by
  unfold isC29Decl at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · cases h

private theorem isC30Decl_spec {od : Option Src.Decl} (h : isC30Decl od = true) :
    ∃ lv ty b1 d1 b2 d2,
      od = some (.defn .defn .safe lv ty
        (.lam b1 d1 (.lam b2 d2 (.proj 50 0 (.var 0))))) ∧
      b1.propWhen.allowsBeta [0] = true ∧ b2.propWhen.allowsBeta [0] = true := by
  unfold isC30Decl at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_, _, _, _, _, _, rfl, h.1, h.2⟩
  · cases h

private theorem isC8Decl_spec {od : Option Src.Decl} (h : isC8Decl od = true) :
    ∃ lv ty e1 r1 r2,
      od = some (.defn .defn .safe lv ty
        (.app (.app (.const 51 [.zero]) e1 .strict r1) (.const 36 []) .strict r2)) ∧
      r1.irrAt [] = true ∧ r2.irrAt [] = false := by
  unfold isC8Decl at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨_, _, _, _, _, rfl, h.1, h.2⟩
  · cases h

private theorem isPrimAddRes_spec {r : Option Src.Resolve} (h : isPrimAddRes r = true) :
    r = some (.prim .add) := by
  unfold isPrimAddRes at h
  split at h
  · rfl
  · cases h

private theorem isC20Decl_spec {od : Option Src.Decl} (h : isC20Decl od = true) :
    ∃ lv ty, od = some (.defn .defn .safe lv ty (.const 34 [.succ .zero])) := by
  unfold isC20Decl at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

private theorem isCase37Res_spec {r : Option Src.Resolve} (h : isCase37Res r = true) :
    r = some (.case 37) := by
  unfold isCase37Res at h
  split at h
  · rfl
  · cases h

private theorem isRec37Decl_spec {od : Option Src.Decl} (h : isRec37Decl od = true) :
    ∃ safe kk lv rules ty, od = some (.recr safe kk lv 0 1 2 0 17 rules ty) := by
  unfold isRec37Decl at h
  split at h
  · exact ⟨_, _, _, _, _, rfl⟩
  · cases h

private theorem isOrdinaryKind_spec {rk : Option Src.RecKind} (h : isOrdinaryKind rk = true) :
    rk = some .ordinary := by
  unfold isOrdinaryKind at h
  split at h
  · rfl
  · cases h

private theorem isMatch57Decl_spec {od : Option Src.Decl} (h : isMatch57Decl od = true) :
    ∃ lv ty b1 d1 b2 d2 b3 d3 b4 d4 b5 d5
      em1 rm1 rn1 r20a rh0 bs1 ds1 em2 rm2 rn2 r20b rh1 bs2 ds2 rh2arg rh2 rs1,
      od = some (.defn .defn .safe lv ty
        (.lam b1 d1 (.lam b2 d2 (.lam b3 d3 (.lam b4 d4 (.lam b5 d5
          (.app (.app (.app (.app (.const 16 [.var 0]) em1 .strict rm1)
            (.var 3) .strict rn1)
            (.app (.var 2) (.const 20 []) .strict r20a) .byName rh0)
            (.lam bs1 ds1
              (.app (.app (.app (.app (.const 16 [.var 0]) em2 .strict rm2)
                (.var 0) .strict rn2)
                (.app (.var 2) (.const 20 []) .strict r20b) .byName rh1)
                (.lam bs2 ds2 (.app (.var 2) (.var 0) .strict rh2arg)) .byName rh2))
            .byName rs1))))))) ∧
      b1.propWhen.allowsBeta [1] = true ∧ b2.propWhen.allowsBeta [1] = true ∧
      b3.propWhen.allowsBeta [1] = true ∧ b4.propWhen.allowsBeta [1] = true ∧
      b5.propWhen.allowsBeta [1] = true ∧ bs1.propWhen.allowsBeta [1] = true ∧
      bs2.propWhen.allowsBeta [1] = true ∧
      rm1.irrAt [1] = true ∧ rn1.irrAt [1] = false ∧ r20a.irrAt [1] = false ∧
      rh0.irrAt [1] = false ∧ rs1.irrAt [1] = false ∧
      rm2.irrAt [1] = true ∧ rn2.irrAt [1] = false ∧ r20b.irrAt [1] = false ∧
      rh1.irrAt [1] = false ∧ rh2.irrAt [1] = false ∧ rh2arg.irrAt [1] = false := by
  unfold isMatch57Decl at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16', h17, h18⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16', h17, h18⟩
  · cases h

private theorem isEqn53Res_spec {r : Option Src.Resolve} (h : isEqn53Res r = true) :
    ∃ thm b53 d53 eMot rm rn b0 d0 e0 re0 b1 d1 e1 re1
      b2 d2 tAdd1 rRec1 rA1 tAdd2 rA3 tOne rA4 rRec2 rA2 re2,
      r = some (.eqn thm
        (.lam b53 d53
          (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) eMot .strict rm)
            (.var 0) .strict rn)
            (.lam b0 d0 e0) .strict re0)
            (.lam b1 d1 e1) .strict re1)
            (.lam b2 d2
              (.app (.app tAdd1 (.app (.const 53 []) (.var 0) .strict rRec1) .strict rA1)
                (.app (.const 53 [])
                  (.app (.app tAdd2 (.var 0) .strict rA3) tOne .strict rA4) .strict rRec2)
                .strict rA2)) .strict re2))) ∧
      b53.propWhen.allowsBeta [] = true ∧ b0.propWhen.allowsBeta [] = true ∧
      b1.propWhen.allowsBeta [] = true ∧ b2.propWhen.allowsBeta [] = true ∧
      rm.irrAt [] = true ∧ rn.irrAt [] = false ∧
      re0.irrAt [] = false ∧ re1.irrAt [] = false ∧ re2.irrAt [] = false ∧
      isOfNatTerm 0 e0 = true ∧ isOfNatTerm 1 e1 = true ∧ isOfNatTerm 1 tOne = true ∧
      isHAddTerm tAdd1 = true ∧ isHAddTerm tAdd2 = true ∧
      rRec1.irrAt [] = false ∧ rA1.irrAt [] = false ∧ rA3.irrAt [] = false ∧
      rA4.irrAt [] = false ∧ rRec2.irrAt [] = false ∧ rA2.irrAt [] = false := by
  unfold isEqn53Res at h
  split at h
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9', h10, h11, h12, h13, h14, h15, h16',
      h17, h18, h19, h20⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, h1, h2, h3, h4, h5, h6, h7, h8', h9', h10, h11, h12, h13, h14, h15, h16',
      h17, h18, h19, h20⟩
  · cases h

private theorem eval_ofNat {p : Src.Program}
    (h31 : checkC31 p = true) (h64 : checkC64 p = true) (h42 : checkC42_43 p = true)
    {k v : Nat} {ρ : Src.Env} {t : Src.Term} (ht : isOfNatTerm v t = true) :
    Src.eval p (k + 1) [] ρ t = .ok (.lit v) := by
  obtain ⟨eTy, ra, rb, rc, rd, rfl, hra, hrb, hrc, hrd⟩ := isOfNatTerm_spec ht
  simp only [checkC31, Bool.and_eq_true, Option.isNone_iff_eq_none] at h31
  obtain ⟨hres31, hd31⟩ := h31
  obtain ⟨_, _, b1, d1, b2, d2, b3, d3, hdecl31, hb1, hb2, hb3⟩ := isC31Decl_spec hd31
  simp only [checkC64, Bool.and_eq_true, Option.isNone_iff_eq_none] at h64
  obtain ⟨hres64, hd64⟩ := h64
  obtain ⟨_, _, b64, d64, eTy64, r64a, r64b, r64c, hdecl64, hb64, hr64a, hr64b, hr64c⟩ :=
    isC64Decl_spec hd64
  simp only [checkC42_43, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none, bne_iff_ne] at h42
  obtain ⟨hres43, hd42, hd43, hz43, hs43⟩ := h42
  obtain ⟨_, _, _, _, _, hdecl42⟩ := isInductSingle_spec hd42
  obtain ⟨_, _, _, _, _, hdecl43⟩ := isCtorArity_spec hd43
  have har43 : p.headArity (.ctor 43) = 3 := by simp only [Src.Program.headArity, hdecl43]
  have hf0 : Src.eval p (k + 1) [] ρ (.const 31 [.zero]) =
      .ok (.clo b1 d1 (.lam b2 d2 (.lam b3 d3 (.proj 42 0 (.var 0)))) [] [0]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres31 hdecl31 (Src.eval_lam ..)
  have hf1 := eval_app_irr eTy hf0 hra (apply_clo_step hb1 (Src.eval_lam ..))
  have hf2 := eval_app_strict hf1 hrb (Src.eval_natLit p (k + 1) [] ρ v)
    (apply_clo_step hb2 (Src.eval_lam ..))
  have h64fn : Src.eval p (k + 1) [] ρ (.const 64 []) =
      .ok (.clo b64 d64 (.app (.app (.app (.const 43 [.zero]) eTy64 .strict r64a)
        (.var 0) .strict r64b) (.var 0) .strict r64c) [] []) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres64 hdecl64 (Src.eval_lam ..)
  let s0 : Src.Slot := .val (.irr (some eTy64) [.val (.lit v)] [])
  have h64v : Src.eval p (k + 1) [] ρ (.app (.const 64 []) (.natLit v) .strict rc) =
      .ok (.con 43 [0] [s0, .val (.lit v)] [.lit v]) := by
    refine eval_app_strict h64fn hrc (Src.eval_natLit ..) (apply_clo_step hb64 ?_)
    have hc43 : Src.eval p k [] [.val (.lit v)] (.const 43 [.zero]) =
        .ok (.pap (.ctor 43) [0] []) := by
      rw [Src.eval_const]
      exact evalConst_ctor_pap hres43 hdecl43 (by decide)
    have hc1 := eval_app_irr eTy64 hc43 hr64a (apply_pap_push (by rw [har43]; simp))
    have hc2 := eval_app_strict hc1 hr64b (eval_var_val 0 rfl) (apply_pap_push (by rw [har43]; simp))
    exact eval_app_strict hc2 hr64c (eval_var_val 0 rfl)
      (apply_pap_fire (by rw [har43]; rfl)
        (fire_ctor_val1 (ps := [s0, .val (.lit v)]) hdecl43 hz43 hs43))
  refine eval_app_strict hf2 hrd h64v (apply_clo_step hb3 ?_)
  rw [Src.eval_proj, eval_var_val 0 rfl, Sem.Result.bind_ok]
  exact projectField_step hdecl42

private theorem eval_hAdd {p : Src.Program}
    (h52 : checkC52 p = true) (h9 : checkC9_10 p = true)
    (h29 : checkC29 p = true) (h30 : checkC30 p = true)
    (h50 : checkC50_51 p = true) (h8 : checkC8_36 p = true)
    {k a b : Nat} {ρ : Src.Env} {tAdd eA eB : Src.Term} {rA rB : Src.Rel}
    (ht : isHAddTerm tAdd = true)
    (hrA : rA.irrAt [] = false) (hrB : rB.irrAt [] = false)
    (heA : Src.eval p (k + 2) [] ρ eA = .ok (.lit a))
    (heB : Src.eval p (k + 2) [] ρ eB = .ok (.lit b)) :
    Src.eval p (k + 2) [] ρ (.app (.app tAdd eA .strict rA) eB .strict rB) =
      .ok (.lit (a + b)) := by
  obtain ⟨e1, r1, e2, r2, e3, r3, e29a, r29a, r29b, r4, rfl,
    hr1, hr2, hr3, hr29a, hr29b, hr4⟩ := isHAddTerm_spec ht
  simp only [checkC52, Bool.and_eq_true, Option.isNone_iff_eq_none] at h52
  obtain ⟨hres52, hd52⟩ := h52
  obtain ⟨_, _, b52a, d52a, b52b, d52b, b52c, d52c, b52d, d52d,
    hdecl52, hb52a, hb52b, hb52c, hb52d⟩ := isC52Decl_spec hd52
  simp only [checkC9_10, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none, bne_iff_ne] at h9
  obtain ⟨hres10, hd9, hd10, hz10, hs10⟩ := h9
  obtain ⟨_, _, _, _, _, hdecl9⟩ := isInductSingle_spec hd9
  obtain ⟨_, _, _, _, _, hdecl10⟩ := isCtorArity_spec hd10
  have har10 : p.headArity (.ctor 10) = 4 := by simp only [Src.Program.headArity, hdecl10]
  simp only [checkC29, Bool.and_eq_true, Option.isNone_iff_eq_none] at h29
  obtain ⟨hres29, hd29⟩ := h29
  obtain ⟨_, _, b29a, d29a, b29b, d29b, e10a, ra, e10b, rb, e10c, rc,
    bx, dx, by_, dy, e30a, rd, re, rf, rg, rh, hdecl29,
    hb29a, hb29b, hbx, hby, hra, hrb, hrc, hrh, hrd, hre, hrf, hrg⟩ := isC29Decl_spec hd29
  simp only [checkC30, Bool.and_eq_true, Option.isNone_iff_eq_none] at h30
  obtain ⟨hres30, hd30⟩ := h30
  obtain ⟨_, _, b30a, d30a, b30b, d30b, hdecl30, hb30a, hb30b⟩ := isC30Decl_spec hd30
  simp only [checkC50_51, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none, bne_iff_ne] at h50
  obtain ⟨hres51, hd50, hd51, hz51, hs51⟩ := h50
  obtain ⟨_, _, _, _, _, hdecl50⟩ := isInductSingle_spec hd50
  obtain ⟨_, _, _, _, _, hdecl51⟩ := isCtorArity_spec hd51
  have har51 : p.headArity (.ctor 51) = 2 := by simp only [Src.Program.headArity, hdecl51]
  simp only [checkC8_36, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none] at h8
  obtain ⟨hres8, hres36', hd8⟩ := h8
  have hres36 := isPrimAddRes_spec hres36'
  obtain ⟨_, _, e8a, r8a, r8b, hdecl8, hr8a, hr8b⟩ := isC8Decl_spec hd8
  let s8 : Src.Slot := .val (.irr (some e8a) [] [])
  let v8 : Src.Value := .con 51 [0] [s8] [.pap (.prim .add) [] []]
  have h8v : Src.eval p (k + 2) [] ρ (.const 8 []) = .ok v8 := by
    rw [Src.eval_const]
    refine evalConst_defn_step hres8 hdecl8 ?_
    have hc51 : Src.eval p (k + 1) [] [] (.const 51 [.zero]) =
        .ok (.pap (.ctor 51) [0] []) := by
      rw [Src.eval_const]
      exact evalConst_ctor_pap hres51 hdecl51 (by decide)
    have hc51_1 := eval_app_irr e8a hc51 hr8a (apply_pap_push (by rw [har51]; simp))
    have hc36 : Src.eval p (k + 1) [] [] (.const 36 []) = .ok (.pap (.prim .add) [] []) := by
      rw [Src.eval_const, Src.evalConst_eq, hres36]
      dsimp only
      rw [Src.headValue_eq]
      rfl
    exact eval_app_strict hc51_1 hr8b hc36
      (apply_pap_fire (by rw [har51]; rfl)
        (fire_ctor_val1 (ps := [s8]) hdecl51 hz51 hs51))
  have h29fn : Src.eval p (k + 2) [] ρ (.const 29 [.zero]) =
      .ok (.clo b29a d29a (.lam b29b d29b
        (.app (.app (.app (.app (.const 10 [.var 0, .var 0, .var 0]) e10a .strict ra)
          e10b .strict rb) e10c .strict rc)
          (.lam bx dx (.lam by_ dy
            (.app (.app (.app (.app (.const 30 [.var 0]) e30a .strict rd)
              (.var 2) .strict re) (.var 1) .strict rf) (.var 0) .strict rg)))
          .strict rh)) [] [0]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres29 hdecl29 (Src.eval_lam ..)
  have h29_1 := eval_app_irr e29a h29fn hr29a (apply_clo_step hb29a (Src.eval_lam ..))
  let s29a : Src.Slot := .val (.irr (some e29a) ρ [])
  let ρ29 : Src.Env := [.val v8, s29a]
  let s10a : Src.Slot := .val (.irr (some e10a) ρ29 [0])
  let s10b : Src.Slot := .val (.irr (some e10b) ρ29 [0])
  let s10c : Src.Slot := .val (.irr (some e10c) ρ29 [0])
  have h29v : Src.eval p (k + 2) [] ρ
      (.app (.app (.const 29 [.zero]) e29a .strict r29a) (.const 8 []) .strict r29b) =
      .ok (.con 10 [0, 0, 0] [s10a, s10b, s10c]
        [.clo bx dx (.lam by_ dy
          (.app (.app (.app (.app (.const 30 [.var 0]) e30a .strict rd)
            (.var 2) .strict re) (.var 1) .strict rf) (.var 0) .strict rg))
          ρ29 [0]]) := by
    refine eval_app_strict h29_1 hr29b h8v (apply_clo_step hb29b ?_)
    have hc10 : Src.eval p (k + 1) [0] ρ29 (.const 10 [.var 0, .var 0, .var 0]) =
        .ok (.pap (.ctor 10) [0, 0, 0] []) := by
      rw [Src.eval_const]
      exact evalConst_ctor_pap hres10 hdecl10 (by decide)
    have hc10_1 := eval_app_irr e10a hc10 hra (apply_pap_push (by rw [har10]; simp))
    have hc10_2 := eval_app_irr e10b hc10_1 hrb (apply_pap_push (by rw [har10]; simp))
    have hc10_3 := eval_app_irr e10c hc10_2 hrc (apply_pap_push (by rw [har10]; simp))
    exact eval_app_strict hc10_3 hrh (Src.eval_lam ..)
      (apply_pap_fire (by rw [har10]; rfl)
        (fire_ctor_val1 (ps := [s10a, s10b, s10c]) hdecl10 hz10 hs10))
  have h52fn : Src.eval p (k + 2) [] ρ (.const 52 [.zero, .zero, .zero]) =
      .ok (.clo b52a d52a (.lam b52b d52b (.lam b52c d52c (.lam b52d d52d
        (.proj 9 0 (.var 0))))) [] [0, 0, 0]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres52 hdecl52 (Src.eval_lam ..)
  have h52_1 := eval_app_irr e1 h52fn hr1 (apply_clo_step hb52a (Src.eval_lam ..))
  have h52_2 := eval_app_irr e2 h52_1 hr2 (apply_clo_step hb52b (Src.eval_lam ..))
  have h52_3 := eval_app_irr e3 h52_2 hr3 (apply_clo_step hb52c (Src.eval_lam ..))
  have hAddFn : Src.eval p (k + 2) [] ρ
      (.app (.app (.app (.app (.const 52 [.zero, .zero, .zero]) e1 .strict r1)
        e2 .strict r2) e3 .strict r3)
        (.app (.app (.const 29 [.zero]) e29a .strict r29a) (.const 8 []) .strict r29b) .strict r4) =
      .ok (.clo bx dx (.lam by_ dy
        (.app (.app (.app (.app (.const 30 [.var 0]) e30a .strict rd)
          (.var 2) .strict re) (.var 1) .strict rf) (.var 0) .strict rg))
        ρ29 [0]) := by
    refine eval_app_strict h52_3 hr4 h29v (apply_clo_step hb52d ?_)
    rw [Src.eval_proj, eval_var_val 0 rfl, Sem.Result.bind_ok]
    exact projectField_step hdecl9
  have hAppA := eval_app_strict hAddFn hrA heA (apply_clo_step hbx (Src.eval_lam ..))
  refine eval_app_strict hAppA hrB heB (apply_clo_step hby ?_)
  let ρ30 : Src.Env := .val (.lit b) :: .val (.lit a) :: ρ29
  have h30fn : Src.eval p (k + 1) [0] ρ30 (.const 30 [.var 0]) =
      .ok (.clo b30a d30a (.lam b30b d30b (.proj 50 0 (.var 0))) [] [0]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres30 hdecl30 (Src.eval_lam ..)
  have h30_1 := eval_app_irr e30a h30fn hrd (apply_clo_step hb30a (Src.eval_lam ..))
  have h30_2 : Src.eval p (k + 1) [0] ρ30
      (.app (.app (.const 30 [.var 0]) e30a .strict rd) (.var 2) .strict re) =
      .ok (.pap (.prim .add) [] []) := by
    refine eval_app_strict h30_1 hre (eval_var_val 2 rfl) (apply_clo_step hb30b ?_)
    rw [Src.eval_proj, eval_var_val 0 rfl, Sem.Result.bind_ok]
    exact projectField_step hdecl50
  have harAdd : p.headArity (.prim .add) = 2 := rfl
  have h30_3 := eval_app_strict h30_2 hrf (eval_var_val 1 rfl)
    (apply_pap_push (by rw [harAdd]; simp))
  exact eval_app_strict h30_3 hrg (eval_var_val 0 rfl)
    (apply_pap_fire (by rw [harAdd]; rfl) fire_prim_add)

private theorem eval_c20 {p : Src.Program} (h20 : checkC20_34 p = true)
    {k : Nat} {ls : Src.Levels} {ρ : Src.Env} :
    Src.eval p (k + 1) ls ρ (.const 20 []) = .ok (.con 34 [1] [] []) := by
  simp only [checkC20_34, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none, bne_iff_ne] at h20
  obtain ⟨hres20, hres34, hd20, hd34, hz34, hs34⟩ := h20
  obtain ⟨_, _, hdecl20⟩ := isC20Decl_spec hd20
  obtain ⟨_, _, _, _, _, hdecl34⟩ := isCtorArity_spec hd34
  rw [Src.eval_const]
  refine evalConst_defn_step hres20 hdecl20 ?_
  rw [Src.eval_const]
  change Src.evalConst p k [1] 34 = .ok (.con 34 [1] [] [])
  rw [Src.evalConst_eq, hres34]
  dsimp only
  rw [hdecl34]
  dsimp only
  rw [Src.headValue_eq]
  have har34 : p.headArity (.ctor 34) = 0 := by simp only [Src.Program.headArity, hdecl34]
  rw [har34]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [Src.fire_ctor, hdecl34]
  dsimp only
  rw [List.drop_nil, List.take_nil, Src.forceAll_nil, Sem.Result.bind_ok]
  simp only [Src.ctorResult, beq_iff_eq, hz34, hs34, ↓reduceIte]

private theorem checkCases16_parts {p : Src.Program} (h16 : checkCases16 p = true) :
    p.table.resolveOf 16 = some (.case 37) ∧
    (∃ safe kk lv rules ty, p.decl? 37 = some (.recr safe kk lv 0 1 2 0 17 rules ty)) ∧
    p.table.recKindOf 37 = some .ordinary ∧
    some 17 = p.known.nat := by
  simp only [checkCases16, Bool.and_eq_true, and_assoc, beq_iff_eq] at h16
  obtain ⟨h1, h2, h3, h4⟩ := h16
  exact ⟨isCase37Res_spec h1, isRec37Decl_spec h2, isOrdinaryKind_spec h3, h4⟩

private theorem evalConst_c16_pap {p : Src.Program} (h16 : checkCases16 p = true)
    {k : Nat} {ls : Src.Levels} :
    Src.evalConst p k ls 16 = .ok (.pap (.cases 16) ls []) := by
  obtain ⟨hres16, ⟨_, _, _, _, _, hdecl37⟩, _, _⟩ := checkCases16_parts h16
  rw [Src.evalConst_eq, hres16]
  dsimp only
  rw [Src.headValue_eq]
  have har16 : p.headArity (.cases 16) = 4 := by
    simp only [Src.Program.headArity, hres16, hdecl37]
  rw [har16]
  rfl

private theorem headArity_c16 {p : Src.Program} (h16 : checkCases16 p = true) :
    p.headArity (.cases 16) = 4 := by
  obtain ⟨hres16, ⟨_, _, _, _, _, hdecl37⟩, _, _⟩ := checkCases16_parts h16
  simp only [Src.Program.headArity, hres16, hdecl37]

private theorem fire_c16_zero_name {p : Src.Program} (h16 : checkCases16 p = true)
    {k : Nat} {sMot s1 : Src.Slot} {t0 : Src.Term} {ρ : Src.Env} {res : Src.Value}
    (he : Src.eval p k [1] ρ t0 = .ok res) :
    Src.fire p (k + 2) (.cases 16) [1]
      [sMot, .val (.lit 0), .name t0 ρ [1], s1] = .ok res := by
  obtain ⟨hres16, ⟨_, _, _, _, _, hdecl37⟩, hkind37, hnat⟩ := checkCases16_parts h16
  rw [Src.fire_cases, Sem.later_succ, hres16]
  dsimp only
  rw [hdecl37, hkind37]
  dsimp only [Option.map]
  simp [Src.RecKind.atLevels, Src.recChosen, Src.Program.selectRule, ← hnat,
    Src.force_val, Src.force_name, he, Src.applyAll_nil, Sem.Result.ofOption]

private theorem fire_c16_succ_lam {p : Src.Program} (h16 : checkCases16 p = true)
    {k n : Nat} {sMot s0 : Src.Slot}
    {b : Src.Binder} {d body : Src.Term} {ρ : Src.Env} {res : Src.Value}
    (hb : b.propWhen.allowsBeta [1] = true)
    (he : Src.eval p k [1] (.val (.lit n) :: ρ) body = .ok res) :
    Src.fire p (k + 2) (.cases 16) [1]
      [sMot, .val (.lit (n + 1)), s0, .name (.lam b d body) ρ [1]] = .ok res := by
  obtain ⟨hres16, ⟨_, _, _, _, _, hdecl37⟩, hkind37, hnat⟩ := checkCases16_parts h16
  rw [Src.fire_cases, Sem.later_succ, hres16]
  dsimp only
  rw [hdecl37, hkind37]
  dsimp only [Option.map]
  simp [Src.RecKind.atLevels, Src.recChosen, Src.Program.selectRule, ← hnat,
    Src.force_val, Src.force_name, Src.eval_lam,
    Src.applyAll_cons, apply_clo_step hb he, Src.applyAll_nil, Sem.Result.ofOption]

private theorem eval_c57_zero {p : Src.Program}
    (h20 : checkC20_34 p = true) (h16 : checkCases16 p = true) (h57 : checkMatch57 p = true)
    {k : Nat} {ρ : Src.Env}
    {eMot eN eH0 eH1 eH2 : Src.Term} {rm rn re0 re1 re2 : Src.Rel}
    {vH0 vH1 vH2 res : Src.Value}
    (hrm : rm.irrAt [] = true) (hrn : rn.irrAt [] = false)
    (hre0 : re0.irrAt [] = false) (hre1 : re1.irrAt [] = false) (hre2 : re2.irrAt [] = false)
    (heN : Src.eval p (k + 4) [] ρ eN = .ok (.lit 0))
    (heH0 : Src.eval p (k + 4) [] ρ eH0 = .ok vH0)
    (heH1 : Src.eval p (k + 4) [] ρ eH1 = .ok vH1)
    (heH2 : Src.eval p (k + 4) [] ρ eH2 = .ok vH2)
    (hh0 : Src.apply p (k + 1) vH0 (.val (.con 34 [1] [] [])) = .ok res) :
    Src.eval p (k + 4) [] ρ
      (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) eMot .strict rm)
        eN .strict rn) eH0 .strict re0) eH1 .strict re1) eH2 .strict re2) = .ok res := by
  simp only [checkMatch57, Bool.and_eq_true, Option.isNone_iff_eq_none] at h57
  obtain ⟨hres57, hd57⟩ := h57
  obtain ⟨_, _, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5,
    em1, rm1, rn1, r20a, rh0, bs1, ds1, em2, rm2, rn2, r20b, rh1, bs2, ds2, rh2arg, rh2, rs1,
    hdecl57, hb1, hb2, hb3, hb4, hb5, _, _,
    hrm1, hrn1, hr20a, hrh0, hrs1, _, _, _, _, _, _⟩ :=
    isMatch57Decl_spec hd57
  have har16 := headArity_c16 h16
  have hf0 : Src.eval p (k + 4) [] ρ (.const 57 [.succ .zero]) =
      .ok (.clo b1 d1 (.lam b2 d2 (.lam b3 d3 (.lam b4 d4 (.lam b5 d5
        (.app (.app (.app (.app (.const 16 [.var 0]) em1 .strict rm1)
          (.var 3) .strict rn1)
          (.app (.var 2) (.const 20 []) .strict r20a) .byName rh0)
          (.lam bs1 ds1
            (.app (.app (.app (.app (.const 16 [.var 0]) em2 .strict rm2)
              (.var 0) .strict rn2)
              (.app (.var 2) (.const 20 []) .strict r20b) .byName rh1)
              (.lam bs2 ds2 (.app (.var 2) (.var 0) .strict rh2arg)) .byName rh2))
          .byName rs1))))) [] [1]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres57 hdecl57 (Src.eval_lam ..)
  have hf1 := eval_app_irr eMot hf0 hrm (apply_clo_step hb1 (Src.eval_lam ..))
  have hf2 := eval_app_strict hf1 hrn heN (apply_clo_step hb2 (Src.eval_lam ..))
  have hf3 := eval_app_strict hf2 hre0 heH0 (apply_clo_step hb3 (Src.eval_lam ..))
  have hf4 := eval_app_strict hf3 hre1 heH1 (apply_clo_step hb4 (Src.eval_lam ..))
  refine eval_app_strict hf4 hre2 heH2 (apply_clo_step hb5 ?_)
  let sMot : Src.Slot := .val (.irr (some eMot) ρ [])
  let ρ5 : Src.Env := [.val vH2, .val vH1, .val vH0, .val (.lit 0), sMot]
  have ha0 : Src.eval p (k + 3) [1] ρ5 (.const 16 [.var 0]) = .ok (.pap (.cases 16) [1] []) := by
    rw [Src.eval_const]
    exact evalConst_c16_pap h16
  have ha1 := eval_app_irr em1 ha0 hrm1 (apply_pap_push (by rw [har16]; simp))
  have ha2 := eval_app_strict ha1 hrn1 (eval_var_val 3 rfl) (apply_pap_push (by rw [har16]; simp))
  have ha3 := eval_app_byName (a := .app (.var 2) (.const 20 []) .strict r20a) ha2 hrh0
    (apply_pap_push (by rw [har16]; simp))
  refine eval_app_byName ha3 hrs1
    (apply_pap_fire (by rw [har16]; rfl) (fire_c16_zero_name h16 ?_))
  exact eval_app_strict (eval_var_val 2 rfl) hr20a (eval_c20 h20) hh0

private theorem eval_c57_one {p : Src.Program}
    (h20 : checkC20_34 p = true) (h16 : checkCases16 p = true) (h57 : checkMatch57 p = true)
    {k : Nat} {ρ : Src.Env}
    {eMot eN eH0 eH1 eH2 : Src.Term} {rm rn re0 re1 re2 : Src.Rel}
    {vH0 vH1 vH2 res : Src.Value}
    (hrm : rm.irrAt [] = true) (hrn : rn.irrAt [] = false)
    (hre0 : re0.irrAt [] = false) (hre1 : re1.irrAt [] = false) (hre2 : re2.irrAt [] = false)
    (heN : Src.eval p (k + 6) [] ρ eN = .ok (.lit 1))
    (heH0 : Src.eval p (k + 6) [] ρ eH0 = .ok vH0)
    (heH1 : Src.eval p (k + 6) [] ρ eH1 = .ok vH1)
    (heH2 : Src.eval p (k + 6) [] ρ eH2 = .ok vH2)
    (hh1 : Src.apply p (k + 1) vH1 (.val (.con 34 [1] [] [])) = .ok res) :
    Src.eval p (k + 6) [] ρ
      (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) eMot .strict rm)
        eN .strict rn) eH0 .strict re0) eH1 .strict re1) eH2 .strict re2) = .ok res := by
  simp only [checkMatch57, Bool.and_eq_true, Option.isNone_iff_eq_none] at h57
  obtain ⟨hres57, hd57⟩ := h57
  obtain ⟨_, _, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5,
    em1, rm1, rn1, r20a, rh0, bs1, ds1, em2, rm2, rn2, r20b, rh1, bs2, ds2, rh2arg, rh2, rs1,
    hdecl57, hb1, hb2, hb3, hb4, hb5, hbs1, _,
    hrm1, hrn1, _, hrh0, hrs1, hrm2, hrn2, hr20b, hrh1, hrh2, _⟩ :=
    isMatch57Decl_spec hd57
  have har16 := headArity_c16 h16
  have hf0 : Src.eval p (k + 6) [] ρ (.const 57 [.succ .zero]) =
      .ok (.clo b1 d1 (.lam b2 d2 (.lam b3 d3 (.lam b4 d4 (.lam b5 d5
        (.app (.app (.app (.app (.const 16 [.var 0]) em1 .strict rm1)
          (.var 3) .strict rn1)
          (.app (.var 2) (.const 20 []) .strict r20a) .byName rh0)
          (.lam bs1 ds1
            (.app (.app (.app (.app (.const 16 [.var 0]) em2 .strict rm2)
              (.var 0) .strict rn2)
              (.app (.var 2) (.const 20 []) .strict r20b) .byName rh1)
              (.lam bs2 ds2 (.app (.var 2) (.var 0) .strict rh2arg)) .byName rh2))
          .byName rs1))))) [] [1]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres57 hdecl57 (Src.eval_lam ..)
  have hf1 := eval_app_irr eMot hf0 hrm (apply_clo_step hb1 (Src.eval_lam ..))
  have hf2 := eval_app_strict hf1 hrn heN (apply_clo_step hb2 (Src.eval_lam ..))
  have hf3 := eval_app_strict hf2 hre0 heH0 (apply_clo_step hb3 (Src.eval_lam ..))
  have hf4 := eval_app_strict hf3 hre1 heH1 (apply_clo_step hb4 (Src.eval_lam ..))
  refine eval_app_strict hf4 hre2 heH2 (apply_clo_step hb5 ?_)
  let sMot : Src.Slot := .val (.irr (some eMot) ρ [])
  let ρ5 : Src.Env := [.val vH2, .val vH1, .val vH0, .val (.lit 1), sMot]
  have ha0 : Src.eval p (k + 5) [1] ρ5 (.const 16 [.var 0]) = .ok (.pap (.cases 16) [1] []) := by
    rw [Src.eval_const]
    exact evalConst_c16_pap h16
  have ha1 := eval_app_irr em1 ha0 hrm1 (apply_pap_push (by rw [har16]; simp))
  have ha2 := eval_app_strict ha1 hrn1 (eval_var_val 3 rfl) (apply_pap_push (by rw [har16]; simp))
  have ha3 := eval_app_byName (a := .app (.var 2) (.const 20 []) .strict r20a) ha2 hrh0
    (apply_pap_push (by rw [har16]; simp))
  refine eval_app_byName ha3 hrs1
    (apply_pap_fire (by rw [har16]; rfl) (fire_c16_succ_lam h16 hbs1 ?_))
  let ρ6 : Src.Env := .val (.lit 0) :: ρ5
  have hb0' : Src.eval p (k + 3) [1] ρ6 (.const 16 [.var 0]) = .ok (.pap (.cases 16) [1] []) := by
    rw [Src.eval_const]
    exact evalConst_c16_pap h16
  have hb1' := eval_app_irr em2 hb0' hrm2 (apply_pap_push (by rw [har16]; simp))
  have hb2' := eval_app_strict hb1' hrn2 (eval_var_val 0 rfl) (apply_pap_push (by rw [har16]; simp))
  have hb3' := eval_app_byName (a := .app (.var 2) (.const 20 []) .strict r20b) hb2' hrh1
    (apply_pap_push (by rw [har16]; simp))
  refine eval_app_byName hb3' hrh2
    (apply_pap_fire (by rw [har16]; rfl) (fire_c16_zero_name h16 ?_))
  exact eval_app_strict (eval_var_val 2 rfl) hr20b (eval_c20 h20) hh1

private theorem eval_c57_succ2 {p : Src.Program}
    (h16 : checkCases16 p = true) (h57 : checkMatch57 p = true)
    {k m : Nat} {ρ : Src.Env}
    {eMot eN eH0 eH1 eH2 : Src.Term} {rm rn re0 re1 re2 : Src.Rel}
    {vH0 vH1 vH2 res : Src.Value}
    (hrm : rm.irrAt [] = true) (hrn : rn.irrAt [] = false)
    (hre0 : re0.irrAt [] = false) (hre1 : re1.irrAt [] = false) (hre2 : re2.irrAt [] = false)
    (heN : Src.eval p (k + 5) [] ρ eN = .ok (.lit (m + 2)))
    (heH0 : Src.eval p (k + 5) [] ρ eH0 = .ok vH0)
    (heH1 : Src.eval p (k + 5) [] ρ eH1 = .ok vH1)
    (heH2 : Src.eval p (k + 5) [] ρ eH2 = .ok vH2)
    (hh2 : Src.apply p k vH2 (.val (.lit m)) = .ok res) :
    Src.eval p (k + 5) [] ρ
      (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) eMot .strict rm)
        eN .strict rn) eH0 .strict re0) eH1 .strict re1) eH2 .strict re2) = .ok res := by
  simp only [checkMatch57, Bool.and_eq_true, Option.isNone_iff_eq_none] at h57
  obtain ⟨hres57, hd57⟩ := h57
  obtain ⟨_, _, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5,
    em1, rm1, rn1, r20a, rh0, bs1, ds1, em2, rm2, rn2, r20b, rh1, bs2, ds2, rh2arg, rh2, rs1,
    hdecl57, hb1, hb2, hb3, hb4, hb5, hbs1, hbs2,
    hrm1, hrn1, _, hrh0, hrs1, hrm2, hrn2, _, hrh1, hrh2, hrh2arg⟩ :=
    isMatch57Decl_spec hd57
  have har16 := headArity_c16 h16
  have hf0 : Src.eval p (k + 5) [] ρ (.const 57 [.succ .zero]) =
      .ok (.clo b1 d1 (.lam b2 d2 (.lam b3 d3 (.lam b4 d4 (.lam b5 d5
        (.app (.app (.app (.app (.const 16 [.var 0]) em1 .strict rm1)
          (.var 3) .strict rn1)
          (.app (.var 2) (.const 20 []) .strict r20a) .byName rh0)
          (.lam bs1 ds1
            (.app (.app (.app (.app (.const 16 [.var 0]) em2 .strict rm2)
              (.var 0) .strict rn2)
              (.app (.var 2) (.const 20 []) .strict r20b) .byName rh1)
              (.lam bs2 ds2 (.app (.var 2) (.var 0) .strict rh2arg)) .byName rh2))
          .byName rs1))))) [] [1]) := by
    rw [Src.eval_const]
    exact evalConst_defn_step hres57 hdecl57 (Src.eval_lam ..)
  have hf1 := eval_app_irr eMot hf0 hrm (apply_clo_step hb1 (Src.eval_lam ..))
  have hf2 := eval_app_strict hf1 hrn heN (apply_clo_step hb2 (Src.eval_lam ..))
  have hf3 := eval_app_strict hf2 hre0 heH0 (apply_clo_step hb3 (Src.eval_lam ..))
  have hf4 := eval_app_strict hf3 hre1 heH1 (apply_clo_step hb4 (Src.eval_lam ..))
  refine eval_app_strict hf4 hre2 heH2 (apply_clo_step hb5 ?_)
  let sMot : Src.Slot := .val (.irr (some eMot) ρ [])
  let ρ5 : Src.Env := [.val vH2, .val vH1, .val vH0, .val (.lit (m + 2)), sMot]
  have ha0 : Src.eval p (k + 4) [1] ρ5 (.const 16 [.var 0]) = .ok (.pap (.cases 16) [1] []) := by
    rw [Src.eval_const]
    exact evalConst_c16_pap h16
  have ha1 := eval_app_irr em1 ha0 hrm1 (apply_pap_push (by rw [har16]; simp))
  have ha2 := eval_app_strict ha1 hrn1 (eval_var_val 3 rfl) (apply_pap_push (by rw [har16]; simp))
  have ha3 := eval_app_byName (a := .app (.var 2) (.const 20 []) .strict r20a) ha2 hrh0
    (apply_pap_push (by rw [har16]; simp))
  refine eval_app_byName ha3 hrs1
    (apply_pap_fire (by rw [har16]; rfl) (fire_c16_succ_lam h16 hbs1 ?_))
  let ρ6 : Src.Env := .val (.lit (m + 1)) :: ρ5
  have hb0' : Src.eval p (k + 2) [1] ρ6 (.const 16 [.var 0]) = .ok (.pap (.cases 16) [1] []) := by
    rw [Src.eval_const]
    exact evalConst_c16_pap h16
  have hb1' := eval_app_irr em2 hb0' hrm2 (apply_pap_push (by rw [har16]; simp))
  have hb2' := eval_app_strict hb1' hrn2 (eval_var_val 0 rfl) (apply_pap_push (by rw [har16]; simp))
  have hb3' := eval_app_byName (a := .app (.var 2) (.const 20 []) .strict r20b) hb2' hrh1
    (apply_pap_push (by rw [har16]; simp))
  refine eval_app_byName hb3' hrh2
    (apply_pap_fire (by rw [har16]; rfl) (fire_c16_succ_lam h16 hbs2 ?_))
  exact eval_app_strict (eval_var_val 2 rfl) hrh2arg (eval_var_val 0 rfl) hh2

private theorem call53_eq_fib {p : Src.Program} (hchk : checkFibSrc p = true) :
    ∀ n : Nat, ∃ k, call53 p k n = .ok (.lit (K1.fib n)) := by
  simp only [checkFibSrc, Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨_, h31, h64, h42, h52, h9, h29, h30, h50, h8, h20, h16, h57, heqn⟩ := hchk
  obtain ⟨_, b53, d53, eMot, rm, rn, b0, d0, e0, re0, b1, d1, e1, re1,
    b2, d2, tAdd1, rRec1, rA1, tAdd2, rA3, tOne, rA4, rRec2, rA2, re2,
    hres53, hb53, hb0, hb1, hb2, hrm, hrn, hre0, hre1, hre2,
    he0, he1, htOne, htAdd1, htAdd2, hrRec1, hrA1, hrA3, hrA4, hrRec2, hrA2⟩ :=
    isEqn53Res_spec heqn
  have h53c : ∀ k, Src.evalConst p (k + 1) [] 53 =
      .ok (.clo b53 d53
        (.app (.app (.app (.app (.app (.const 57 [.succ .zero]) eMot .strict rm)
          (.var 0) .strict rn)
          (.lam b0 d0 e0) .strict re0)
          (.lam b1 d1 e1) .strict re1)
          (.lam b2 d2
            (.app (.app tAdd1 (.app (.const 53 []) (.var 0) .strict rRec1) .strict rA1)
              (.app (.const 53 [])
                (.app (.app tAdd2 (.var 0) .strict rA3) tOne .strict rA4) .strict rRec2)
              .strict rA2)) .strict re2) [] []) := fun k => by
    rw [Src.evalConst_eq, hres53]
    dsimp only
    rw [Sem.later_succ, Src.eval_lam]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨7, ?_⟩
      simp only [call53]
      rw [h53c 6, Sem.Result.bind_ok]
      refine apply_clo_step hb53 ?_
      exact eval_c57_zero h20 h16 h57 (k := 2)
        hrm hrn hre0 hre1 hre2
        (eval_var_val 0 rfl)
        (Src.eval_lam ..) (Src.eval_lam ..) (Src.eval_lam ..)
        (apply_clo_step hb0 (eval_ofNat h31 h64 h42 (k := 1) he0))
    | 1 =>
      refine ⟨9, ?_⟩
      simp only [call53]
      rw [h53c 8, Sem.Result.bind_ok]
      refine apply_clo_step hb53 ?_
      exact eval_c57_one h20 h16 h57 (k := 2)
        hrm hrn hre0 hre1 hre2
        (eval_var_val 0 rfl)
        (Src.eval_lam ..) (Src.eval_lam ..) (Src.eval_lam ..)
        (apply_clo_step hb1 (eval_ofNat h31 h64 h42 (k := 1) he1))
    | m + 2 =>
      obtain ⟨k1, hk1⟩ := ih m (by omega)
      obtain ⟨k2, hk2⟩ := ih (m + 1) (by omega)
      let K := max k1 k2
      have hm1 : call53 p (K + 2) m = .ok (.lit (K1.fib m)) :=
        (call53_mono p m).ok (by omega) hk1
      have hm2 : call53 p (K + 2) (m + 1) = .ok (.lit (K1.fib (m + 1))) :=
        (call53_mono p (m + 1)).ok (by omega) hk2
      refine ⟨K + 9, ?_⟩
      simp only [call53]
      rw [h53c (K + 8), Sem.Result.bind_ok]
      refine apply_clo_step hb53 ?_
      refine eval_c57_succ2 h16 h57 (k := K + 3) (m := m)
        hrm hrn hre0 hre1 hre2
        (eval_var_val 0 rfl)
        (Src.eval_lam ..) (Src.eval_lam ..) (Src.eval_lam ..)
        (apply_clo_step hb2 ?_)
      have hLeft : Src.eval p (K + 2) [] [.val (.lit m), .val (.lit (m + 2))]
          (.app (.const 53 []) (.var 0) .strict rRec1) = .ok (.lit (K1.fib m)) :=
        eval_call53_app hrRec1 (eval_var_val 0 rfl) hm1
      have hArg2 : Src.eval p (K + 2) [] [.val (.lit m), .val (.lit (m + 2))]
          (.app (.app tAdd2 (.var 0) .strict rA3) tOne .strict rA4) = .ok (.lit (m + 1)) :=
        eval_hAdd h52 h9 h29 h30 h50 h8 htAdd2 hrA3 hrA4
          (eval_var_val 0 rfl)
          (eval_ofNat h31 h64 h42 (k := K + 1) htOne)
      have hRight : Src.eval p (K + 2) [] [.val (.lit m), .val (.lit (m + 2))]
          (.app (.const 53 [])
            (.app (.app tAdd2 (.var 0) .strict rA3) tOne .strict rA4) .strict rRec2) =
          .ok (.lit (K1.fib (m + 1))) :=
        eval_call53_app hrRec2 hArg2 hm2
      exact eval_hAdd h52 h9 h29 h30 h50 h8 htAdd1 hrA1 hrA2 hLeft hRight

private theorem checkRoot46_parts {p : Src.Program} (hr : checkRoot46 p = true) :
    (∃ a, p.roots[0]? = some (a, 46)) ∧
    p.table.resolveOf 46 = none ∧
    ∃ lv ty b d r,
      p.decl? 46 = some (.defn .defn .safe lv ty
        (.lam b d (.app (.const 53 []) (.var 0) .strict r))) ∧
      b.propWhen.allowsBeta [] = true ∧ r.irrAt [] = false := by
  simp only [checkRoot46, Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none] at hr
  obtain ⟨hroot, hres46, hd46⟩ := hr
  exact ⟨isRoot46Entry_spec hroot, hres46, isRoot46Decl_spec hd46⟩

/-- **Exact functional specification of `fib`'s checked source program**:
for every `n : Nat`, evaluating root 0 (`entry`, constant `46`) of the checked
`fib` source program terminates at some clock `k` with `.lit (K1.fib n)`. -/
theorem fib_src_eval {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    (n : Nat) :
    ∃ k, Src.run f.src k 46 [.lit n] = .ok (.lit (K1.fib n)) := by
  have hchk : checkFibSrc f.src = true := by
    have h := checkFibSrc_fib
    rw [hf] at h
    exact h
  have hr46 : checkRoot46 f.src = true := by
    simp only [checkFibSrc, Bool.and_eq_true, and_assoc] at hchk
    exact hchk.1
  obtain ⟨_, hres46, _, _, b, d, r, hdecl46, hb, hr⟩ := checkRoot46_parts hr46
  obtain ⟨k, hk⟩ := call53_eq_fib hchk n
  refine ⟨k + 1, ?_⟩
  rw [Src.run_eq]
  have h46c : Src.evalConst f.src (k + 1) [] 46 =
      .ok (.clo b d (.app (.const 53 []) (.var 0) .strict r) [] []) :=
    evalConst_defn_step hres46 hdecl46 (Src.eval_lam ..)
  rw [h46c, Sem.Result.bind_ok, List.map_cons, List.map_nil, Src.applyAll_cons]
  have happ : Src.apply f.src (k + 1)
      (.clo b d (.app (.const 53 []) (.var 0) .strict r) [] []) (.val (.lit n)) =
      .ok (.lit (K1.fib n)) :=
    apply_clo_step hb (eval_call53_app hr (eval_var_val 0 rfl) hk)
  rw [happ, Sem.Result.bind_ok, Src.applyAll_nil]

/-- **Any `Nat` observation produced by `CheckedProgram` on `fib` at input `x`
equals `K1.fib x`.** Combines `fib_src_eval` with `Src.run_mono` (via `CheckedProgram`'s
clock monotonicity). -/
theorem obs_nat_eq_K1_fib {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    {x y k : Nat} {v : Sem.Lang.Val CheckedProgram}
    (hrun : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x]) k = .ok v)
    (hobs : Sem.Lang.obs (S := CheckedProgram) v = some (.nat y)) :
    y = K1.fib x := by
  have hchk : checkFibSrc f.src = true := by
    have h := checkFibSrc_fib
    rw [hf] at h
    exact h
  have hr46 : checkRoot46 f.src = true := by
    simp only [checkFibSrc, Bool.and_eq_true, and_assoc] at hchk
    exact hchk.1
  obtain ⟨⟨a, hroot⟩, _, _⟩ := checkRoot46_parts hr46
  obtain ⟨k', hk'⟩ := fib_src_eval hf x
  have hrun' : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x]) k' =
      .ok (IxCC.Lam.Erase.Input.ofProgram f.src f.checked, .lit (K1.fib x)) := by
    change IxCC.Lam.Erase.Proof.srcRun ⟨f.src, f.checked⟩ (0, [x]) k' = _
    simp only [IxCC.Lam.Erase.Proof.srcRun, hroot, List.map_cons, List.map_nil, hk',
      Sem.Result.map, Sem.Result.bind_ok]
  have heq := (Sem.Lang.mono (⟨f.src, f.checked⟩ : CheckedProgram) (0, [x])).eq_of_ne_timeout
    (by rw [hrun]; simp) (by rw [hrun']; simp)
  rw [hrun, hrun', Sem.Result.ok.injEq] at heq
  rw [heq] at hobs
  have hobs' : Sem.Lang.obs (S := CheckedProgram)
      (IxCC.Lam.Erase.Input.ofProgram f.src f.checked, .lit (K1.fib x)) =
      some (.nat (K1.fib x)) := rfl
  rw [hobs'] at hobs
  exact (Sem.Obs.nat.inj (Option.some.inj hobs)).symm

/-- **`fib` (untyped backend) read at Lean's `K1.fib`**: any accepted claim
`Prog::main0(x) = Prog::Obj::N(y)` on a world-checked prepared program implies
`y.val = K1.fib x.val`. -/
theorem accepted_eq_K1_fib {f : Recheck.FrontFir} (hf : Recheck.runFir cfg program cert = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {x y : G}
    (acc : Accepted prepared 0 [.field x] (.construct objQName "N" [.field y])) :
    y.val = K1.fib x.val := by
  obtain ⟨k, v, hrun, hobs⟩ := accepted hf hlow prepared hw acc
  exact obs_nat_eq_K1_fib hf hrun hobs

/-! ## Kernel-Verified Typed Aiur Instance (`K1.fib`) -/

private def exceptIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Pure `Nat`-level Boolean summary of the typed Aiur lowering of `fib`
(zero `ZMod`, zero `Aiur.Modules.prepare`, zero dependent proof terms):
`Recheck.runFir` succeeds, monovariant `Fir.ShapeInfer.infer` passes
`TypedBackward.natCoreProgram`, `TypedLower.lowerProgram` succeeds, and
export 0 has an unboxed `Field`-`Nat` return representation. -/
def typedLowerSummary : Except Recheck.Err Recheck.FrontFir → Bool
  | .error _ => false
  | .ok f =>
    let shapeCert := Fir.ShapeInfer.infer f.fir (TypedRep.shapeInferConfig f.src)
    TypedBackward.natCoreProgram f.fir shapeCert &&
    match TypedLower.lowerProgram f.fir shapeCert {} with
    | .error _ => false
    | .ok lp =>
      match lp.exportReps[0]? with
      | some retRep => retRep.isFieldNat
      | none => false

set_option maxRecDepth 1000000 in
/-- **The kernel's evaluation of the typed Aiur lowering on `fib`**:
`Recheck.runFir`, `Fir.ShapeInfer.infer`, `TypedBackward.natCoreProgram`,
and `TypedLower.lowerProgram` all succeed in Lean's kernel over pure `Nat`
data, giving export 0 an unboxed `Field`-`Nat` return representation. -/
theorem typedLowerSummary_fib :
    typedLowerSummary (Recheck.runFir cfg program cert) = true := by
  decide +kernel

/-- The kernel-verified front-end, shape certificate, and typed Aiur lowering
bundle for the `fib` closure (`typedLowerSummary_fib`). -/
structure FibTypedLowered where
  front : Recheck.FrontFir
  frontEq : Recheck.runFir cfg program cert = .ok front
  shapeCert : Fir.Shape.ShapeCert
  natCoreOk : TypedBackward.natCoreProgram front.fir shapeCert = true
  lowered : TypedLower.LoweredProgram
  loweredEq : TypedLower.lowerProgram front.fir shapeCert {} = .ok lowered
  retRep : TypedRep.Rep
  retRepEq : lowered.exportReps[0]? = some retRep
  retRepFieldNat : retRep.isFieldNat = true

/-- The concrete, kernel-verified `FibTypedLowered` bundle for `fib`,
extracted from `typedLowerSummary_fib`. -/
noncomputable def fibTypedLowered : FibTypedLowered :=
  match hf : Recheck.runFir cfg program cert with
  | .error _ => by
    exfalso
    have h := typedLowerSummary_fib
    rw [hf] at h
    cases h
  | .ok f =>
    let shapeCert := Fir.ShapeInfer.infer f.fir (TypedRep.shapeInferConfig f.src)
    if hnc : TypedBackward.natCoreProgram f.fir shapeCert = true then
      match hlow : TypedLower.lowerProgram f.fir shapeCert {} with
      | .error _ => by
        exfalso
        have h := typedLowerSummary_fib
        rw [hf] at h
        simp only [typedLowerSummary, Bool.and_eq_true] at h
        have h2 := h.2
        change (match TypedLower.lowerProgram f.fir shapeCert {} with
          | .error _ => false
          | .ok lp =>
            match lp.exportReps[0]? with
            | some retRep => retRep.isFieldNat
            | none => false) = true at h2
        rw [hlow] at h2
        cases h2
      | .ok lp =>
        match hret : lp.exportReps[0]? with
        | none => by
          exfalso
          have h := typedLowerSummary_fib
          rw [hf] at h
          simp only [typedLowerSummary, Bool.and_eq_true] at h
          have h2 := h.2
          change (match TypedLower.lowerProgram f.fir shapeCert {} with
            | .error _ => false
            | .ok lp =>
              match lp.exportReps[0]? with
              | some retRep => retRep.isFieldNat
              | none => false) = true at h2
          rw [hlow] at h2
          dsimp only at h2
          rw [hret] at h2
          cases h2
        | some retRep =>
          if hfn : retRep.isFieldNat = true then
            ⟨f, hf, shapeCert, hnc, lp, hlow, retRep, hret, hfn⟩
          else by
            exfalso
            have h := typedLowerSummary_fib
            rw [hf] at h
            simp only [typedLowerSummary, Bool.and_eq_true] at h
            have h2 := h.2
            change (match TypedLower.lowerProgram f.fir shapeCert {} with
              | .error _ => false
              | .ok lp =>
                match lp.exportReps[0]? with
                | some retRep => retRep.isFieldNat
                | none => false) = true at h2
            rw [hlow] at h2
            dsimp only at h2
            rw [hret] at h2
            exact hfn h2
    else by
      exfalso
      have h := typedLowerSummary_fib
      rw [hf] at h
      simp only [typedLowerSummary, Bool.and_eq_true] at h
      exact hnc h.1

/-- The demand-linked Goldilocks Formal Aiur module for `fibTypedLowered`. -/
noncomputable abbrev fibTypedModule : Aiur.Modules.Program G :=
  TypedLower.linkedProgram G fibTypedLowered.lowered

/-- **End-to-end `fib` theorem (typed / unboxed Aiur backend, `K1.fib`)**:
with **no** remaining front-end, shape-inference, `natCoreProgram`, lowering,
export-representation, coverage, or source-progress hypotheses and **no**
stuck-source disjunct, any world-checked Goldilocks circuit claim asserting
`Prog::main0(x) = y` implies **`y.val = K1.fib x.val`**. -/
theorem fib_typed_accepted_eq_K1_fib
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : TypedWorld.checkTypedWorld prepared.environment.source fibTypedLowered.lowered = true)
    {x y : G}
    (acc : Accepted prepared 0 [.field x] (.field y)) :
    y.val = K1.fib x.val := by
  obtain ⟨⟨_, hexp⟩, hcov⟩ := front fibTypedLowered.frontEq
  obtain ⟨k, v, hrun, hobs⟩ :=
    TypedClaim.typed_accepted_nat_sound
      fibTypedLowered.frontEq fibTypedLowered.natCoreOk fibTypedLowered.loweredEq
      prepared hw hexp fibTypedLowered.retRepEq fibTypedLowered.retRepFieldNat
      (as := [x]) acc (hcov x.val) (neverStuck fibTypedLowered.frontEq x.val)
  exact obs_nat_eq_K1_fib fibTypedLowered.frontEq hrun hobs

/-- **End-to-end `fib` theorem from a `CompiledCert.TypedCert` + `checkMemo`**:
given any certified `.ixa` artifact (`CompiledCert.TypedCert`) for
`fibTypedLowered` and trace rows accepted by `tcert.plan.checkMemo` for
`Prog::main0(x) = y`, **`y.val = K1.fib x.val`** (no separate world-check,
front-end, lowering, or source-progress hypotheses). -/
theorem fib_typedCert_accepted_eq_K1_fib
    {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (tcert : CompiledCert.TypedCert
      (P := fibTypedLowered.front.fir) (shapeCert := fibTypedLowered.shapeCert)
      (sched := {}) (lp := fibTypedLowered.lowered) prepared 0)
    {x y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed tcert.compiled.circuit.system
      ⟨tcert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase tcert.dcfg root =
      Aiur.Circuit.Erasure.message tcert.compiled.circuit.system
        ⟨tcert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ tcert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : tcert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues tcert.compiled.specialized.program.enums wires
      (Aiur.entryValues [.field x]))
    (decoded : output.decode tcert.compiled.specialized.program.enums = some (.field y)) :
    y.val = K1.fib x.val :=
  fib_typed_accepted_eq_K1_fib prepared tcert.worldOk
    (tcert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)

private def untypedLowerOk : Except Recheck.Err Recheck.FrontFir → Bool
  | .ok f => exceptIsOk (lowerProgram f.fir)
  | .error _ => false

set_option maxRecDepth 1000000 in
/-- **The kernel's evaluation of untyped `Lower.lowerProgram` on `fib`**:
lowering the front half's Fir program succeeds. -/
theorem lowerProgram_fib_ok : untypedLowerOk (Recheck.runFir cfg program cert) = true := by
  decide +kernel

/-- The untyped lowering of `fib` exists (`lowerProgram_fib_ok`). -/
theorem exists_lowerProgram {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg program cert = .ok f) :
    ∃ prog, lowerProgram f.fir = .ok prog := by
  have h := lowerProgram_fib_ok
  rw [hf] at h
  cases hl : lowerProgram f.fir with
  | ok prog => exact ⟨prog, rfl⟩
  | error _ => simp [untypedLowerOk, hl, exceptIsOk] at h

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.Fib.fib_src_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fib_src_eval

/--
info: 'IxCC.AiurBackend.Fib.obs_nat_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms obs_nat_eq_K1_fib

/--
info: 'IxCC.AiurBackend.Fib.accepted_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms accepted_eq_K1_fib

/--
info: 'IxCC.AiurBackend.Fib.typedLowerSummary_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms typedLowerSummary_fib

/--
info: 'IxCC.AiurBackend.Fib.fib_typed_accepted_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fib_typed_accepted_eq_K1_fib

/--
info: 'IxCC.AiurBackend.Fib.fib_typedCert_accepted_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fib_typedCert_accepted_eq_K1_fib

/--
info: 'IxCC.AiurBackend.Fib.lowerProgram_fib_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgram_fib_ok

end IxCC.AiurBackend.Fib
