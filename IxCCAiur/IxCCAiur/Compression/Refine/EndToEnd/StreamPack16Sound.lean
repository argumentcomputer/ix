import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.IxVM.B2M16Linear
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsSound

/-! # Execution of the sixteen-byte packing intrinsic on the live stream link

The certified stream gate checks each wrapper's source address, arity and
parameter slots. For the sixteen-byte packer it also checks the complete
FIR code. The four word computations use disjoint temporaries. This file
recovers the concrete FIR execution without an external execution premise.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.Pack16

open IxCC.Fir (Arg Code CtorInfo Env Fun FunId Program Val)
open IxCC.Src.NatMap (get?_insert get?_insert_self get?_insert_ne)
open CertifiedBindings23Concrete CodecBytesBoundSound
open FrontendBindings (Pack16ModCand Pack16ModFirOk)

private def word (a b c d : UInt8) :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

private theorem packWord (P : Program) (ρ : Env) (k : Code) (x r : Nat)
    (a b c d : UInt8) (fresh : x+3 < r)
    (ha : ρ.get? x = some (.lit (.nat a.toNat)))
    (hb : ρ.get? (x+1) = some (.lit (.nat b.toNat)))
    (hc : ρ.get? (x+2) = some (.lit (.nat c.toNat)))
    (hd : ρ.get? (x+3) = some (.lit (.nat d.toNat))) :
    ∃ u : Env, IxCC.Fir.eval P 0 ρ [] (wordCode x r k) = IxCC.Fir.eval P 0 u [] k ∧
      u.get? (r+9) = some (.lit (.nat (word a b c d))) ∧
      ∀ i, i < r → u.get? i = ρ.get? i := by
  unfold wordCode
  rw [firEval_bind_prim (evalRhs_natMod (m := a.toNat) (n := 256) (by exact ha) rfl),
    Nat.mod_eq_of_lt a.toNat_lt]
  rw [firEval_bind_prim (evalRhs_natMod (m := b.toNat) (n := 256)
      (by simp (disch := omega) only [Arg.eval, get?_insert_ne, hb]) rfl), Nat.mod_eq_of_lt b.toNat_lt]
  rw [firEval_bind_prim (evalRhs_natMod (m := c.toNat) (n := 256)
      (by simp (disch := omega) only [Arg.eval, get?_insert_ne, hc]) rfl), Nat.mod_eq_of_lt c.toNat_lt]
  rw [firEval_bind_prim (evalRhs_natMod (m := d.toNat) (n := 256)
      (by simp (disch := omega) only [Arg.eval, get?_insert_ne, hd]) rfl), Nat.mod_eq_of_lt d.toNat_lt]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := d.toNat) rfl
      (by simp [Arg.eval, get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := c.toNat) (n := 256 * d.toNat)
      (by simp [Arg.eval, get?_insert]) (by simp [Arg.eval, get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := c.toNat + 256 * d.toNat) rfl
      (by simp [Arg.eval, get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := b.toNat) (n := 256 * (c.toNat + 256 * d.toNat))
      (by simp [Arg.eval, get?_insert]) (by simp [Arg.eval, get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256)
      (n := b.toNat + 256 * (c.toNat + 256 * d.toNat)) rfl
      (by simp [Arg.eval, get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.toNat)
      (n := 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)))
      (by simp [Arg.eval, get?_insert]) (by simp [Arg.eval, get?_insert]))]
  refine ⟨_, rfl, get?_insert_self .., ?_⟩
  intro i hi
  simp (disch := omega) only [get?_insert_ne]

private theorem bindWord {P : Program} {ρ : Env} {k : Code} {x r : Nat}
    (a b c d : UInt8) {ret : Val} (fresh : x+3 < r)
    (ha : ρ.get? x = some (.lit (.nat a.toNat)))
    (hb : ρ.get? (x+1) = some (.lit (.nat b.toNat)))
    (hc : ρ.get? (x+2) = some (.lit (.nat c.toNat)))
    (hd : ρ.get? (x+3) = some (.lit (.nat d.toNat)))
    (next : ∀ u : Env, u.get? (r+9) = some (.lit (.nat (word a b c d))) →
      (∀ i, i < r → u.get? i = ρ.get? i) → IxCC.Fir.eval P 0 u [] k = .ok ret) :
    IxCC.Fir.eval P 0 ρ [] (wordCode x r k) = .ok ret := by
  obtain ⟨u, step, value, frame⟩ := packWord P ρ k x r a b c d fresh ha hb hc hd
  exact step.trans (next u value frame)

/-- Each word consumes four distinct inputs. By the fourth step the first
three results remain in slots 25, 35 and 45, independent of the input bytes. -/
theorem run {P : Program} {g : FunId} {fd : Fun} {out : CtorInfo}
    (found : P.fun? g = some fd) (params : fd.params.map Prod.fst = List.range 16)
    (checked : checkedResult fd.body = some out)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) :
    IxCC.Fir.run P 1 g
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
        (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
      .ok (firQuad4 out
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
        (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
        (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
        (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))) := by
  obtain ⟨arity, body⟩ := checkedResult_sound checked
  have len : fd.params.length = 16 := by simpa using congrArg List.length params
  rw [firRun_unfold found (by simp [len]), params, body, code]
  refine bindWord b0 b1 b2 b3 (by decide) ?_ ?_ ?_ ?_ ?_
  iterate 4 rfl
  intro ρ₁ w0 keep₁
  refine bindWord b4 b5 b6 b7 (by decide) ?_ ?_ ?_ ?_ ?_
  iterate 4
    rw [keep₁ _ (by decide)]
    rfl
  intro ρ₂ w1 keep₂
  refine bindWord b8 b9 b10 b11 (by decide) ?_ ?_ ?_ ?_ ?_
  iterate 4
    rw [keep₂ _ (by decide), keep₁ _ (by decide)]
    rfl
  intro ρ₃ w2 keep₃
  refine bindWord b12 b13 b14 b15 (by decide) ?_ ?_ ?_ ?_ ?_
  iterate 4
    rw [keep₃ _ (by decide), keep₂ _ (by decide), keep₁ _ (by decide)]
    rfl
  intro ρ₄ w3 keep₄
  have h0 := (keep₄ 25 (by decide)).trans
    ((keep₃ 25 (by decide)).trans ((keep₂ 25 (by decide)).trans w0))
  have h1 := (keep₄ 35 (by decide)).trans ((keep₃ 35 (by decide)).trans w1)
  have h2 := (keep₄ 45 (by decide)).trans w2
  change ρ₄.get? 55 = _ at w3
  rw [firEval_bind_ctor
    (vs := [.lit (.nat (word b0 b1 b2 b3)), .lit (.nat (word b4 b5 b6 b7)),
            .lit (.nat (word b8 b9 b10 b11)), .lit (.nat (word b12 b13 b14 b15))])
    (by simp only [IxCC.Fir.evalArgs, Arg.eval, h0, h1, h2, w3])
    (by simp [arity])]
  exact firEval_ret_var (get?_insert_self ..)

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run

/-- Recover the work function and its actual result constructor from the
per-function check. The intrinsic name and parameter list are taken from
the linked program, with no hard-coded function or constructor numbers. -/
private theorem bound {src : IxCC.Src.Program} {l : Driver.TypedLinked}
    {lp : TypedLower.LoweredProgram} {g : FunId}
    (ok : checkBoundFunB2M16 src l lp g = true)
    (kind : boundFunIntrinsic? src l g = some "ixvm.bytes.pack16_mod") :
    ∃ fd out, (StructuredEntry.functionsOnly l.firWork).fun? g = some fd ∧
      fd.params.map Prod.fst = List.range 16 ∧ checkedResult fd.body = some out := by
  unfold checkBoundFunB2M16 at ok
  unfold boundFunIntrinsic? at kind
  cases h : l.firWork.fun? g with
  | none => simp [h] at kind
  | some fd =>
    simp only [h] at kind ok
    rw [kind] at ok
    cases addr : Driver.funAddress? src fd with
    | none => simp [addr] at ok
    | some a =>
      simp only [addr, shipped29B2M16KindOfSymbol, expectedB2M16BindingArity, bne_self_eq_false,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ok
      obtain ⟨⟨⟨_, args⟩, _⟩, out, result⟩ := ok
      exact ⟨fd, out, h, args, result⟩

/-- Recover the actual packer from a live linked v7 program. -/
theorem linked {src : IxCC.Src.Program} {l : Driver.TypedLinked}
    (ok : checkLinkedB2M16_29 src l = true) :
    ∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some "ixvm.bytes.pack16_mod" ∧
      ∃ fd out, (StructuredEntry.functionsOnly l.firWork).fun? g = some fd ∧
        fd.params.map Prod.fst = List.range 16 ∧ checkedResult fd.body = some out := by
  obtain ⟨g, member, sym⟩ := (checkLinkedB2M16_29_sound ok).2.2.2.2.2.1
  refine ⟨g, member, sym, ?_⟩
  unfold checkLinkedB2M16_29 at ok
  simp only [Bool.and_eq_true, and_assoc] at ok
  have tail := ok.2.2.2.2.2
  split at tail
  · simp only [Bool.and_eq_true, and_assoc] at tail
    exact bound (List.all_eq_true.mp tail.1 g member) sym
  · contradiction

/-- The packer's FIR obligation in the existing binding certificate
is a consequence of its body check and a single tick of slack. -/
theorem firOk {P : Program} {c : Pack16ModCand} {fd : Fun} {slack : Nat}
    (found : P.fun? c.fid = some fd)
    (params : fd.params.map Prod.fst = List.range 16)
    (checked : checkedResult fd.body = some c.cOut)
    (room : 1 ≤ slack) : Pack16ModFirOk P c slack := by
  intro a b c₁ d e f g h i j k m n p q s
  exact ⟨1, room, run found params checked a b c₁ d e f g h i j k m n p q s⟩

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linked

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.firOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firOk

open IxCCAiur.IxVM.B2M16Linear (pack16BytesMod pack16BytesMod_of_lt256)

/-- A successful call at one tick returns the four words computed by the
IxVM verifier's own packing function. -/
def Executes (src : IxCC.Src.Program) (l : Driver.TypedLinked) : Prop :=
  ∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some "ixvm.bytes.pack16_mod" ∧
    ∃ out : CtorInfo, out.arity = 4 ∧
      ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8,
      let q := pack16BytesMod b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat
        b6.toNat b7.toNat b8.toNat b9.toNat b10.toNat b11.toNat b12.toNat b13.toNat
        b14.toNat b15.toNat
      IxCC.Fir.run (StructuredEntry.functionsOnly l.firWork) 1 g
        ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
          (fun b => Val.lit (.nat b.toNat))) =
        .ok (firQuad4 out q.w0 q.w1 q.w2 q.w3)

theorem executes {src : IxCC.Src.Program} {l : Driver.TypedLinked}
    (ok : checkLinkedB2M16_29 src l = true) : Executes src l := by
  obtain ⟨g, mem, sym, fd, out, found, params, checked⟩ := linked ok
  refine ⟨g, mem, sym, out, (checkedResult_sound checked).1, ?_⟩
  intro a b c d e f h i j k m n p q s t
  rw [pack16BytesMod_of_lt256]
  exact run found params checked a b c d e f h i j k m n p q s t

/-- info: 'IxCC.AiurBackend.StreamBindings.Pack16.executes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms executes

end IxCC.AiurBackend.StreamBindings.Pack16
