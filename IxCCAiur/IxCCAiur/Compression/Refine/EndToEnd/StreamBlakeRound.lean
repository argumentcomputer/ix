import IxCCAiur.Compression.Refine.EndToEnd.StreamBlake

/-! Straight-line simulation of the eight BLAKE3 mixing steps. Every register
read is checked against the number of preceding instructions. The first
two registers hold the state and message, the rest are natural numbers. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace IxCC.AiurBackend.StreamBlake
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env Rep Rhs)
open IxCCAiur.IxVM.Blake3Linear
open CertifiedBindings23Concrete

private inductive Step where
  | state (i : Nat)
  | msg (i : Nat)
  | add (a b : Nat)
  | red (a : Nat)
  | xor (a b : Nat)
  | shr (a n : Nat)
  | shl (a n : Nat)
  | lor (a b : Nat)

private def mix (t a b c d x y : Nat) : List Step :=
  [.add a b, .red t, .add (t+1) x, .red (t+2),
   .xor d (t+3), .shr (t+4) 16, .shl (t+4) 16, .red (t+6), .lor (t+5) (t+7),
   .add c (t+8), .red (t+9),
   .xor b (t+10), .shr (t+11) 12, .shl (t+11) 20, .red (t+13), .lor (t+12) (t+14),
   .add (t+3) (t+15), .red (t+16), .add (t+17) y, .red (t+18),
   .xor (t+8) (t+19), .shr (t+20) 8, .shl (t+20) 24, .red (t+22), .lor (t+21) (t+23),
   .add (t+10) (t+24), .red (t+25),
   .xor (t+15) (t+26), .shr (t+27) 7, .shl (t+27) 25, .red (t+29), .lor (t+28) (t+30)]

private def column (t i : Nat) : List Step :=
  [.state i, .state (i+4), .state (i+8), .state (i+12), .msg (2*i), .msg (2*i+1)] ++
    mix (t+6) t (t+1) (t+2) (t+3) (t+4) (t+5)

private def diagonal (t i a b c d : Nat) : List Step :=
  [.msg i, .msg (i+1)] ++ mix (t+2) a b c d t (t+1)

private def schedule : List Step :=
  column 2 0 ++ column 40 1 ++ column 78 2 ++ column 116 3 ++
  diagonal 154 8 27 77 110 146 ++ diagonal 188 10 65 115 148 32 ++
  diagonal 222 12 103 153 34 70 ++ diagonal 256 14 141 39 72 108

private def outputs : List Nat :=
  [175, 209, 243, 277, 289, 187, 221, 255, 250, 284, 182, 216, 214, 248, 282, 180]

private def Step.rhs (cb : CtorInfo) : Step → Rhs
  | .state i => .proj 0 cb.key i
  | .msg i => .proj 1 cb.key i
  | .add a b => .prim .natAdd [.var a, .var b]
  | .red a => .prim .natMod [.var a, .lit (.nat 4294967296)]
  | .xor a b => .prim .natXor [.var a, .var b]
  | .shr a n => .prim .natShr [.var a, .lit (.nat n)]
  | .shl a n => .prim .natShl [.var a, .lit (.nat n)]
  | .lor a b => .prim .natLor [.var a, .var b]

private def emit (cb : CtorInfo) (t : Nat) : List Step → Code
  | [] => .bind t (.ctor cb (outputs.map Arg.var)) (.ret (.var t))
  | op :: ops => .bind t (op.rhs cb) (emit cb (t+1) ops)

def roundCode (cb : CtorInfo) : Code := emit cb 2 schedule

private def fields (s : Block16) : List Nat :=
  [s.m0, s.m1, s.m2, s.m3, s.m4, s.m5, s.m6, s.m7,
    s.m8, s.m9, s.m10, s.m11, s.m12, s.m13, s.m14, s.m15]

private def Step.value (s m : Block16) (r : Nat → Nat) : Step → Nat
  | .state i => (fields s).getD i 0
  | .msg i => (fields m).getD i 0
  | .add a b => r a + r b
  | .red a => r a % 4294967296
  | .xor a b => Nat.xor (r a) (r b)
  | .shr a n => Nat.shiftRight (r a) n
  | .shl a n => Nat.shiftLeft (r a) n
  | .lor a b => Nat.lor (r a) (r b)

private def store (r : Nat → Nat) (t v i : Nat) : Nat :=
  if i = t then v else r i

private def simulate (s m : Block16) (t : Nat) (r : Nat → Nat) : List Step → List Nat
  | [] => outputs.map r
  | op :: ops => simulate s m (t+1) (store r t (op.value s m r)) ops

private def live (t i : Nat) : Bool := decide (2 ≤ i ∧ i < t)

private def Step.valid (t : Nat) : Step → Bool
  | .state i | .msg i => decide (i < 16)
  | .add a b | .xor a b | .lor a b => live t a && live t b
  | .red a | .shr a _ | .shl a _ => live t a

private def valid (t : Nat) : List Step → Bool
  | [] => outputs.all (live t)
  | op :: ops => op.valid t && valid (t+1) ops

private def natVal (n : Nat) : Val := .lit (.nat n)

private structure Registers (ρ : Env) (cb : CtorInfo) (s m : Block16) (t : Nat) (r : Nat → Nat) : Prop where
  state : ρ.get? 0 = some (block cb s)
  msg : ρ.get? 1 = some (block cb m)
  words : ∀ i, live t i → ρ.get? i = some (natVal (r i))

variable {P : Program} {ρ : Env} {cb : CtorInfo} {s m : Block16} {t : Nat} {r : Nat → Nat}

private theorem Registers.write (h : Registers ρ cb s m t r) (ht : 2 ≤ t) (v : Nat) :
    Registers (ρ.insert t (natVal v)) cb s m (t+1) (fun i => if i = t then v else r i) := by
  refine ⟨by simp [IxCC.Src.NatMap.get?_insert, show 0 ≠ t by omega, h.state],
    by simp [IxCC.Src.NatMap.get?_insert, show 1 ≠ t by omega, h.msg], ?_⟩
  intro i hi
  simp only [live, decide_eq_true_eq] at hi
  by_cases he : i = t
  · simp [he, IxCC.Src.NatMap.get?_insert_self]
  · simp [IxCC.Src.NatMap.get?_insert, he, h.words i (by simp [live]; omega)]

private theorem Registers.arg (h : Registers ρ cb s m t r) {i : Nat} (hi : live t i) :
    Arg.eval ρ (.var i) = some (.lit (.nat (r i))) := by
  simp [Arg.eval, h.words i hi, natVal]

private theorem project {x i : Nat} (hi : i < 16) (hx : ρ.get? x = some (block cb s)) :
    IxCC.Fir.evalRhs P ρ (.proj x cb.key i) = .ok (natVal ((fields s).getD i 0)) := by
  have hl : i < (fields s).length := hi
  change ρ.get? x = some (.ctor cb ((fields s).map natVal)) at hx
  simp [IxCC.Fir.evalRhs, hx, IxCC.Fir.Val.asCtor, IxCC.Sem.Result.ofOption,
    List.getD, hl]

open private IxCC.AiurBackend.BigNatWholeProof.evalRhs_natShl
  IxCC.AiurBackend.BigNatWholeProof.evalRhs_natShr from IxCCAiur.BigNatWholeProof

private theorem Registers.step (h : Registers ρ cb s m t r) (op : Step) (hv : op.valid t) :
    IxCC.Fir.evalRhs P ρ (op.rhs cb) = .ok (natVal (op.value s m r)) := by
  cases op <;> simp only [Step.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  · exact project hv h.state
  · exact project hv h.msg
  · exact evalRhs_natAdd (h.arg hv.1) (h.arg hv.2)
  · exact evalRhs_natMod (h.arg hv) rfl
  · simp [Step.rhs, IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, h.arg hv.1, h.arg hv.2,
      IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp,
      IxCC.Src.PrimOp.eval2, natVal, Step.value]
  · exact IxCC.AiurBackend.BigNatWholeProof.evalRhs_natShr (h.arg hv) rfl
  · exact IxCC.AiurBackend.BigNatWholeProof.evalRhs_natShl (h.arg hv) rfl
  · simp [Step.rhs, IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, h.arg hv.1, h.arg hv.2,
      IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp,
      IxCC.Src.PrimOp.eval2, natVal, Step.value]

private theorem Registers.read (h : Registers ρ cb s m t r) {xs : List Nat} (hv : xs.all (live t)) :
    IxCC.Fir.evalArgs ρ (xs.map Arg.var) = some ((xs.map r).map natVal) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [List.map_cons, IxCC.Fir.evalArgs, h.arg hv.1, ih hv.2, natVal]

private theorem emit_correct (ha : cb.arity = 16) (steps : List Step) (ht : 2 ≤ t)
    (h : Registers ρ cb s m t r) (hv : valid t steps) :
    IxCC.Fir.eval P 0 ρ [] (emit cb t steps) =
      .ok (.ctor cb ((simulate s m t r steps).map natVal)) := by
  induction steps generalizing t r ρ with
  | nil =>
    rw [emit, firEval_bind_ctor (h.read (xs := outputs) hv) (by simp [ha, outputs])]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | cons op ops ih =>
    simp only [valid, Bool.and_eq_true] at hv
    rw [emit, IxCC.Fir.eval, h.step op hv.1, simulate]
    · exact ih (by omega) (h.write ht _) hv.2
    · intro a b he; cases op <;> cases he

private theorem schedule_valid : valid 2 schedule = true := by decide +kernel
private theorem stored (r : Nat → Nat) (t v i : Nat) :
    store r t v i = if i = t then v else r i := rfl

private theorem simulate_round (s m : Block16) :
    simulate s m 2 (fun _ => 0) schedule = fields (roundNat s m) := by
  simp (config := {maxSteps := 2500000}) [simulate, schedule, column, diagonal, mix,
    Step.value, fields, List.getD, outputs, stored, -Nat.mod_add_mod, -Nat.add_mod_mod, -List.cons.injEq]
  rfl
theorem round_of_body {g : FunId} {fd : Fun} {r0 r1 : Rep}
    (hfun : P.fun? g = some fd)
    (hp : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = roundCode cb) (har : cb.arity = 16) :
    Round P g cb := by
  intro s m
  rw [firRun_unfold hfun (by simp [hp]), hp, hbody]
  let initial := IxCC.Fir.bindAll .leaf [0, 1] [block cb s, block cb m]
  have h : Registers initial cb s m 2 (fun _ => 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [initial, IxCC.Fir.bindAll, IxCC.Src.NatMap.get?_insert]
    · simp [initial, IxCC.Fir.bindAll, IxCC.Src.NatMap.get?_insert]
    · intro i hi
      simp [live] at hi
      omega
  change IxCC.Fir.eval P 0 initial [] (emit cb 2 schedule) = _
  rw [emit_correct har schedule (by decide) h schedule_valid, simulate_round]
  rfl

end IxCC.AiurBackend.StreamBlake
