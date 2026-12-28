import IxCC.Xv.Select.CarryChain
import IxCC.Xv.Select.Proof.Pending
import IxCC.Xv.Select.Proof.Place
import IxCC.Xv.Validate.Proof.Seq
import IxCC.Xv.Validate.Proof.RowSim
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Correctness of Certified Post-Selection Carry-Chain Fusion (`Xv.Select.Proof.CarryChain`)

Proves `optFunc_spec`, `optProgram_eval_eq`, and `optProgram_sim` (`Sem.Sim Eq id`)
for `IxCC.Xv.Select.CarryChain.optProgram`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.CarryChain

open IxCC.X86 (GPR Memory)
open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select.CarryChain

/-! ## 1. Auxiliary relations, `EnvEq`, and `execXmmSeq` -/

/-- Two environments agree outside the eliminated register set `D`. -/
def EnvEq (D : List VReg) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ u, u ∉ D → ρ₁[u]? = ρ₂[u]?

theorem EnvEq.refl (D : List VReg) (ρ : Env) : EnvEq D ρ ρ := fun _ _ => rfl

theorem EnvEq.symm {D : List VReg} {ρ₁ ρ₂ : Env} (h : EnvEq D ρ₁ ρ₂) : EnvEq D ρ₂ ρ₁ :=
  fun u hu => (h u hu).symm

theorem EnvEq.trans {D : List VReg} {ρ₁ ρ₂ ρ₃ : Env} (h1 : EnvEq D ρ₁ ρ₂) (h2 : EnvEq D ρ₂ ρ₃) :
    EnvEq D ρ₁ ρ₃ := fun u hu => (h1 u hu).trans (h2 u hu)

theorem EnvEq.mono {D₁ D₂ : List VReg} {ρ₁ ρ₂ : Env} (hsub : ∀ u ∈ D₁, u ∈ D₂)
    (h : EnvEq D₁ ρ₁ ρ₂) : EnvEq D₂ ρ₁ ρ₂ :=
  fun u hu => h u fun h1 => hu (hsub u h1)

theorem EnvEq.insert {D : List VReg} {ρ₁ ρ₂ : Env} (h : EnvEq D ρ₁ ρ₂) (x : VReg) (v : Word) :
    EnvEq D (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro u hu
  by_cases hx : x = u
  · subst hx; simp
  · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
    simp [beq_false_of_ne hx, h u hu]

theorem EnvEq.readAll {D : List VReg} {ρ₁ ρ₂ : Env} (h : EnvEq D ρ₁ ρ₂) :
    ∀ {xs : List VReg}, (∀ u ∈ xs, u ∉ D) → readAll ρ₁ xs = readAll ρ₂ xs
  | [], _ => rfl
  | x :: xs, hx => by
      simp only [Xv.readAll, List.mapM_cons, bind, h x (hx x (.head _))]
      cases ρ₂[x]? with
      | none => rfl
      | some w =>
        have ih : xs.mapM (ρ₁[·]?) = xs.mapM (ρ₂[·]?) :=
          EnvEq.readAll h (fun u hu => hx u (.tail _ hu))
        simp [ih]

theorem EnvEq.bindParams {D : List VReg} {ρ₁ ρ₂ ρ₁' : Env} (h : EnvEq D ρ₁ ρ₂) :
    ∀ {xs : List VReg} {vs : List Word}, Lir.bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', Lir.bindParams ρ₂ xs vs = some ρ₂' ∧ EnvEq D ρ₁' ρ₂'
  | [], [], hb => by
      simp only [Lir.bindParams, Option.some.injEq] at hb
      subst hb; exact ⟨ρ₂, rfl, h⟩
  | [], _ :: _, hb => by simp [Lir.bindParams] at hb
  | _ :: _, [], hb => by simp [Lir.bindParams] at hb
  | x :: xs, v :: vs, hb => by
      simp only [Lir.bindParams] at hb ⊢
      exact (h.insert x v).bindParams hb

private theorem evalAmode_agree {ρ₁ ρ₂ : Env} {ctx : Word} {a : Amode VReg}
    (ha : ∀ u ∈ a.regs, ρ₁[u]? = ρ₂[u]?) :
    evalAmode ρ₁ ctx a = evalAmode ρ₂ ctx a := by
  rcases a with ⟨base, index, disp⟩
  cases base with
  | none =>
    cases index with
    | none => rfl
    | some xs =>
      obtain ⟨x, s⟩ := xs
      have hx : ρ₁[x]? = ρ₂[x]? := ha x (by simp [Amode.regs])
      unfold evalAmode; simp [hx]
  | some b0 =>
    cases b0 with
    | ctx =>
      cases index with
      | none => rfl
      | some xs =>
        obtain ⟨x, s⟩ := xs
        have hx : ρ₁[x]? = ρ₂[x]? := ha x (by simp [Amode.regs])
        unfold evalAmode; simp [hx]
    | r b =>
      cases index with
      | none =>
        have hb : ρ₁[b]? = ρ₂[b]? := ha b (by simp [Amode.regs])
        unfold evalAmode; simp [hb]
      | some xs =>
        obtain ⟨x, s⟩ := xs
        have hb : ρ₁[b]? = ρ₂[b]? := ha b (by simp [Amode.regs])
        have hx : ρ₁[x]? = ρ₂[x]? := ha x (by simp [Amode.regs])
        unfold evalAmode; simp [hb, hx]

theorem EnvEq.evalAmode {D : List VReg} {ρ₁ ρ₂ : Env} {ctx : Word} {a : Amode VReg}
    (h : EnvEq D ρ₁ ρ₂) (ha : ∀ u ∈ a.regs, u ∉ D) :
    evalAmode ρ₁ ctx a = evalAmode ρ₂ ctx a :=
  evalAmode_agree (fun u hu => h u (ha u hu))

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private def execXmmSeq (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word)
    (is : List (Inst VReg)) (ext : ExternSpec.ExternEnv := ExternSpec.ExternEnv.empty) :
    Option (Env × X86.Xmms × Memory) :=
  match is with
  | [] => some (ρ, xmms, mem)
  | i :: is => do
      let (ρ', xmms', mem') ← Inst.execXmm ρ xmms mem ctx i ext
      execXmmSeq ρ' xmms' mem' ctx is ext

private theorem execXmm_ext_eq {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word}
    {i : Inst VReg} {ext₁ ext₂ : ExternSpec.ExternEnv}
    (hne : ∀ id a r, i ≠ .externCall id a r) :
    Inst.execXmm ρ xmms mem ctx i ext₁ = Inst.execXmm ρ xmms mem ctx i ext₂ := by
  cases i <;> first | rfl | exact absurd rfl (hne _ _ _)

private theorem execXmmSeq_ext_eq {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word}
    {ext₁ ext₂ : ExternSpec.ExternEnv} :
    ∀ {is : List (Inst VReg)},
      (∀ i ∈ is, ∀ id a r, i ≠ .externCall id a r) →
      execXmmSeq ρ xmms mem ctx is ext₁ = execXmmSeq ρ xmms mem ctx is ext₂
  | [], _ => rfl
  | i :: is, h => by
      simp only [execXmmSeq, bind]
      rw [execXmm_ext_eq (ext₂ := ext₂) (h i (.head _))]
      cases Inst.execXmm ρ xmms mem ctx i ext₂ with
      | none => rfl
      | some r => rcases r with ⟨ρ1, xm1, m1⟩; exact execXmmSeq_ext_eq (fun j hj => h j (.tail _ hj))

private theorem execXmmSeq_append {ρ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv} :
    ∀ {is js : List (Inst VReg)},
      execXmmSeq ρ xmms mem ctx is ext = some (ρ', xmms', mem') →
      execXmmSeq ρ xmms mem ctx (is ++ js) ext = execXmmSeq ρ' xmms' mem' ctx js ext
  | [], _, h => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | i :: is, js, h => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      simp only [List.cons_append, execXmmSeq, bind, h1, Option.bind_some]
      exact execXmmSeq_append hrest

private theorem execXmmSeq_append_inv {ρ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv} :
    ∀ {is js : List (Inst VReg)},
      execXmmSeq ρ xmms mem ctx (is ++ js) ext = some (ρ', xmms', mem') →
      ∃ ρ1 xm1 m1, execXmmSeq ρ xmms mem ctx is ext = some (ρ1, xm1, m1) ∧
        execXmmSeq ρ1 xm1 m1 ctx js ext = some (ρ', xmms', mem')
  | [], _, h => ⟨ρ, xmms, mem, rfl, h⟩
  | i :: is, js, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      obtain ⟨ρ2, xm2, m2, his, hjs⟩ := execXmmSeq_append_inv hrest
      exact ⟨ρ2, xm2, m2, by simp [execXmmSeq, bind, h1, his], hjs⟩

theorem execXmm_nonvec {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word} {i : Inst VReg}
    {ext : ExternSpec.ExternEnv}
    (hnv : ∀ v, i ≠ .vec v) (hn16 : ∀ vop d s1 s2, i ≠ .vec16 vop d s1 s2)
    (hnk : ∀ k a r, i ≠ .externCall k a r := by intro _ _ _ e; cases e) :
    Inst.execXmm ρ xmms mem ctx i ext =
      (Inst.exec ρ mem ctx i ext).map fun (ρ', mem') => (ρ', xmms, mem') := by
  cases i with
  | vec v => exact absurd rfl (hnv v)
  | vec16 vop d s1 s2 => exact absurd rfl (hn16 vop d s1 s2)
  | externCall k a r => exact absurd rfl (hnk k a r)
  | op o defs args =>
    simp only [Inst.execXmm, Inst.exec, bind, pure]
    cases bindRow o defs args with
    | none => rfl
    | some bs =>
      simp only [Option.bind_some]
      cases execBound [(o, bs)] ρ mem ctx <;> rfl
  | fused p pargs c defs cargs =>
    simp only [Inst.execXmm, Inst.exec, bind, pure]
    cases bindRow p [] pargs with
    | none => rfl
    | some pb =>
      simp only [Option.bind_some]
      cases bindRow c defs cargs with
      | none => rfl
      | some cb =>
        simp only [Option.bind_some]
        cases execBound [(p, pb), (c, cb)] ρ mem ctx <;> rfl
  | chain parts =>
    simp only [Inst.execXmm, Inst.exec, bind, pure]
    cases bindParts parts with
    | none => rfl
    | some bp =>
      simp only [Option.bind_some]
      cases execBound bp ρ mem ctx <;> rfl
  | move dst src =>
    simp only [Inst.execXmm, Inst.exec, bind, pure]
    cases ρ[src]? <;> rfl
  | zero dst =>
    simp only [Inst.execXmm, Inst.exec, bind, pure]
    cases execRows [(zeroRow, [.reg .rax, .reg .rax])] { registers := fun _ => 0, memory := mem } <;> rfl
  | call _ _ _ => rfl

/-! ## 2. `Placer` / `execBound` agreement, frame, and memory-independence -/

private theorem readBack_not_mem {core : X86.Core} :
    ∀ {reads : List (VReg × GPR)} {ρ : Env} {u : VReg},
      u ∉ reads.map Prod.fst → (readBack core ρ reads)[u]? = ρ[u]?
  | [], _, _, _ => rfl
  | (x, r) :: rest, ρ, u, hu => by
      simp only [List.map_cons, List.mem_cons, not_or] at hu
      change (readBack core (ρ.insert x (core.readReg r)) rest)[u]? = ρ[u]?
      rw [readBack_not_mem hu.2, Std.HashMap.getElem?_insert]
      simp [beq_false_of_ne (Ne.symm hu.1)]

private theorem readBack_agree {core : X86.Core} :
    ∀ {reads : List (VReg × GPR)} {ρ₁ ρ₂ : Env} {u : VReg},
      (u ∈ reads.map Prod.fst ∨ ρ₁[u]? = ρ₂[u]?) →
      (readBack core ρ₁ reads)[u]? = (readBack core ρ₂ reads)[u]?
  | [], _, _, _, h => by simp at h; exact h
  | (x, r) :: rest, ρ₁, ρ₂, u, h => by
      change (readBack core (ρ₁.insert x (core.readReg r)) rest)[u]? =
        (readBack core (ρ₂.insert x (core.readReg r)) rest)[u]?
      apply readBack_agree
      by_cases hmem : u ∈ rest.map Prod.fst
      · exact .inl hmem
      · right
        by_cases hxu : x = u
        · subst hxu; simp
        · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
          simp only [beq_false_of_ne hxu, Bool.false_eq_true, ↓reduceIte]
          rcases h with hm | heq
          · simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact absurd rfl hxu
            · exact absurd hm' hmem
          · exact heq

private theorem readBack_mem_nodup {core : X86.Core} :
    ∀ {reads : List (VReg × GPR)} {ρ : Env} {x : VReg} {r : GPR},
      (reads.map Prod.fst).Nodup → (x, r) ∈ reads →
      (readBack core ρ reads)[x]? = some (core.readReg r)
  | [], _, _, _, _, h => nomatch h
  | (y, ry) :: rest, ρ, x, r, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      change (readBack core (ρ.insert y (core.readReg ry)) rest)[x]? = some (core.readReg r)
      rcases List.mem_cons.1 hmem with hhead | htail
      · injection hhead with hxy hry; subst hxy hry
        rw [readBack_not_mem hnd.1]; simp
      · exact readBack_mem_nodup hnd.2 htail

private theorem readBack_append (core : X86.Core) (ρ : Env) (r1 r2 : List (VReg × GPR)) :
    readBack core ρ (r1 ++ r2) = readBack core (readBack core ρ r1) r2 := by
  simp [readBack, List.foldl_append]

private def boundNoMem : Bound VReg → Bool
  | .input _ (.m _) | .memory _ _ => false
  | _ => true

private def xargNoMem : XArg VReg → Bool
  | .m _ => false
  | _ => true

private theorem placer_take_loads_reads {p p' : Placer} {r : GPR} (h : p.take = some (r, p')) :
    p'.loads = p.loads ∧ p'.reads = p.reads := by
  unfold Placer.take at h
  cases hf : p.free with
  | nil => simp [hf] at h
  | cons g gs =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

private theorem placer_use_loads_reads {p p' : Placer} {v : VReg} {r : GPR} (h : p.use v = some (r, p')) :
    (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 = v) ∧ p'.reads = p.reads := by
  unfold Placer.use at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨g, p1⟩, htake, rfl, rfl⟩ := h
  obtain ⟨hL, hR⟩ := placer_take_loads_reads htake
  refine ⟨fun l hl => ?_, hR⟩
  rcases List.mem_cons.1 hl with rfl | hl'
  · exact .inr rfl
  · exact .inl (hL ▸ hl')

private theorem placer_amode_loads_reads {p p' : Placer} {am : Amode VReg} {m : X86.MemAddr}
    (h : p.amode am = some (m, p')) :
    (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ am.regs) ∧ p'.reads = p.reads := by
  rcases am with ⟨base, idx, disp⟩
  unfold Placer.amode at h
  have hB : ∃ ob pB,
      (∀ l ∈ pB.loads, l ∈ p.loads ∨ l.2 ∈ (match base with | some (.r b) => [b] | _ => [])) ∧
      pB.reads = p.reads ∧
      (match idx with
       | none => some ({ base := ob, index := none, scale := X86.Scale.one, displacement := disp.toUInt32 }, pB)
       | some (x, s) => do
           let (r, p1) ← pB.use x
           let ir ← indexReg r
           pure ({ base := ob, index := some ir, scale := s, displacement := disp.toUInt32 }, p1)) = some (m, p') := by
    cases base with
    | none =>
      refine ⟨none, p, fun _ hl => .inl hl, rfl, ?_⟩
      cases idx <;> simpa [bind, pure] using h
    | some b0 =>
      cases b0 with
      | ctx =>
        refine ⟨some X86.GPR.r15, p, fun _ hl => .inl hl, rfl, ?_⟩
        cases idx <;> simpa [bind, pure] using h
      | r b =>
        cases hu : p.use b with
        | none => simp [hu, bind] at h
        | some rp =>
          obtain ⟨r, p1⟩ := rp
          simp only [hu, bind, pure, Option.bind_some] at h
          obtain ⟨hL, hR⟩ := placer_use_loads_reads hu
          refine ⟨some r, p1, fun l hl => (hL l hl).imp id (by simp), hR, ?_⟩
          cases idx with
          | none => simpa [bind, pure] using h
          | some xs =>
            obtain ⟨x, s'⟩ := xs
            cases hu2 : p1.use x with
            | none => simp [hu2] at h
            | some rp2 =>
              obtain ⟨r2, p2⟩ := rp2
              simp only [hu2, Option.bind_some] at h
              cases hir : indexReg r2 with
              | none => simp [hir] at h
              | some ir =>
                simp only [hir, Option.bind_some] at h
                simpa [bind, pure, hu2, hir] using h
  obtain ⟨ob, pB, hBL, hBR, hrest⟩ := hB
  have hI : (∀ l ∈ p'.loads, l ∈ pB.loads ∨ l.2 ∈ (match idx with | some (x, _) => [x] | _ => [])) ∧
      p'.reads = pB.reads := by
    cases idx with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨_, rfl⟩ := hrest
      exact ⟨fun _ hl => .inl hl, rfl⟩
    | some xs =>
      obtain ⟨x, s'⟩ := xs
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨⟨r, p1⟩, hu, ir, _, _, rfl⟩ := hrest
      obtain ⟨hL, hR⟩ := placer_use_loads_reads hu
      exact ⟨fun l hl => (hL l hl).imp id (by simp), hR⟩
  refine ⟨fun l hl => ?_, hI.2.trans hBR⟩
  rcases hI.1 l hl with hlB | hlI
  · rcases hBL l hlB with hlp | hlB'
    · exact .inl hlp
    · right; cases base with | none => simp at hlB' | some b0 => cases b0 <;> simp [Amode.regs] at hlB' ⊢; exact .inl hlB'
  · right; cases idx with | none => simp at hlI | some xs => obtain ⟨x, s'⟩ := xs; simp [Amode.regs] at hlI ⊢; exact .inr hlI

private theorem placer_bound_loads_reads {p p' : Placer} {b : Bound VReg} {arg : Option X86.Arg}
    (h : p.bound b = some (arg, p')) :
    (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ b.uses) ∧
    p'.reads.map Prod.fst = b.defs ++ p.reads.map Prod.fst ∧
    (boundNoMem b = true → ∀ a ∈ arg.toList, !a.isMem = true) := by
  cases b with
  | input s a =>
    cases a with
    | r y =>
      simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, p1⟩, hu, rfl, rfl⟩ := h
      obtain ⟨hL, hR⟩ := placer_use_loads_reads hu
      exact ⟨fun l hl => (hL l hl).imp id (by simp [Bound.uses, XArg.regs]), by rw [hR]; simp [Bound.defs],
             fun _ a ha => by simp at ha; subst ha; rfl⟩
    | i w =>
      simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hl => .inl hl, by simp [Bound.defs], fun _ a ha => by simp at ha; subst ha; rfl⟩
    | m am =>
      simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨m, p1⟩, ham, rfl, rfl⟩ := h
      obtain ⟨hL, hR⟩ := placer_amode_loads_reads ham
      exact ⟨fun l hl => by simpa [Bound.uses, XArg.regs] using hL l hl, by rw [hR]; simp [Bound.defs], fun hc => by cases hc⟩
  | memory s am =>
    simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨m, p1⟩, ham, rfl, rfl⟩ := h
    obtain ⟨hL, hR⟩ := placer_amode_loads_reads ham
    exact ⟨fun l hl => by simpa [Bound.uses] using hL l hl, by rw [hR]; simp [Bound.defs], fun hc => by cases hc⟩
  | output s x =>
    simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨r, p1⟩, htake, rfl, rfl⟩ := h
    obtain ⟨hL, hR⟩ := placer_take_loads_reads htake
    exact ⟨fun l hl => .inl (hL ▸ hl), by simp [Bound.defs, hR], fun _ a ha => by simp at ha; subst ha; rfl⟩
  | tied s a x =>
    simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨r, p1⟩, hu, rfl, rfl⟩ := h
    obtain ⟨hL, hR⟩ := placer_use_loads_reads hu
    exact ⟨fun l hl => (hL l hl).imp id (by simp [Bound.uses]), by simp [Bound.defs, hR],
           fun _ a ha => by simp at ha; subst ha; rfl⟩
  | fixedUse i a =>
    simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun l hl => by rcases List.mem_cons.1 hl with rfl | hl; exact .inr (by simp [Bound.uses]); exact .inl hl,
           by simp [Bound.defs], fun _ a ha => by simp at ha⟩
  | fixedDef i x =>
    simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hl => .inl hl, by simp [Bound.defs], fun _ a ha => by simp at ha⟩
  | fixedTied i a x =>
    simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun l hl => by rcases List.mem_cons.1 hl with rfl | hl; exact .inr (by simp [Bound.uses]); exact .inl hl,
           by simp [Bound.defs], fun _ a ha => by simp at ha⟩

private theorem placer_bounds_loads_reads :
    ∀ {bs : List (Bound VReg)} {p p' : Placer} {args : List X86.Arg},
      p.bounds bs = some (args, p') →
      (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ bs.flatMap Bound.uses) ∧
      p'.reads.map Prod.fst = (bs.flatMap Bound.defs).reverse ++ p.reads.map Prod.fst ∧
      ((∀ b ∈ bs, boundNoMem b = true) → ∀ a ∈ args, !a.isMem = true)
  | [], p, p', args, h => by
      simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, by simp, fun _ _ ha => nomatch ha⟩
  | b :: bs, p, p', args, h => by
      simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨oa, p1⟩, hb, ⟨as, p2⟩, hbs, rfl, rfl⟩ := h
      obtain ⟨hL1, hR1, hM1⟩ := placer_bound_loads_reads hb
      obtain ⟨hL2, hR2, hM2⟩ := placer_bounds_loads_reads hbs
      refine ⟨fun l hl => ?_, ?_, fun hnm a ha => ?_⟩
      · rcases hL2 l hl with hl1 | hl2
        · rcases hL1 l hl1 with hlp | hlb
          · exact .inl hlp
          · exact .inr (by simp [hlb])
        · exact .inr (by simp [hl2])
      · rw [hR2, hR1]
        have hbd : b.defs.reverse = b.defs := by cases b <;> rfl
        simp [List.flatMap_cons, List.reverse_append, hbd, List.append_assoc]
      · rcases List.mem_append.1 ha with h1 | h2
        · exact hM1 (hnm b (.head _)) a h1
        · exact hM2 (fun b' hb' => hnm b' (.tail _ hb')) a h2

private theorem placeParts_loads_reads :
    ∀ {parts : List (X86.Op × List (Bound VReg))} {acc acc' : List (X86.Op × List X86.Arg)} {p p' : Placer},
      parts.foldlM placePart (acc, p) = some (acc', p') →
      (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ (parts.flatMap (·.2)).flatMap Bound.uses) ∧
      p'.reads.map Prod.fst = ((parts.flatMap (·.2)).flatMap Bound.defs).reverse ++ p.reads.map Prod.fst ∧
      ((∀ part ∈ parts, ∀ b ∈ part.2, boundNoMem b = true) →
        ∀ m ∈ acc', m ∈ acc ∨ (∀ a ∈ m.2, !a.isMem = true) ∧ ∃ part ∈ parts, m.1 = part.1)
  | [], acc, acc', p, p', h => by
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, by simp, fun _ _ hm => .inl hm⟩
  | part :: rest, acc, acc', p, p', h => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨acc1, p1⟩, hp1, hrest⟩ := h
      simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
      obtain ⟨⟨args, p1'⟩, hb, rfl, rfl⟩ := hp1
      obtain ⟨hL1, hR1, hM1⟩ := placer_bounds_loads_reads hb
      obtain ⟨hL2, hR2, hM2⟩ := placeParts_loads_reads hrest
      refine ⟨fun l hl => ?_, ?_, fun hnm m hm => ?_⟩
      · rcases hL2 l hl with hl1 | hl2
        · rcases hL1 l hl1 with hlp | hlb
          · exact .inl hlp
          · exact .inr (by simp [hlb])
        · exact .inr (by simp [hl2])
      · rw [hR2, hR1]
        simp [List.flatMap_cons, List.flatMap_append, List.reverse_append, List.append_assoc]
      · rcases hM2 (fun q hq => hnm q (.tail _ hq)) m hm with hm1 | ⟨ha, q, hq, ho⟩
        · rcases List.mem_append.1 hm1 with hacc | hsingle
          · exact .inl hacc
          · simp only [List.mem_singleton] at hsingle; subst hsingle
            exact .inr ⟨hM1 (hnm part (.head _)), part, .head _, rfl⟩
        · exact .inr ⟨ha, q, .tail _ hq, ho⟩

private theorem bindSlots_uses_defs_nomem :
    ∀ {ss : List X86.Slot} {defs defs' : List VReg} {args args' : List (XArg VReg)} {bs : List (Bound VReg)},
      bindSlots ss defs args = some (bs, defs', args') →
      (∀ u ∈ bs.flatMap Bound.uses, u ∈ xargsRegs args) ∧
      (∀ d ∈ bs.flatMap Bound.defs, d ∈ defs) ∧
      (∀ u ∈ xargsRegs args', u ∈ xargsRegs args) ∧
      (∀ d ∈ defs', d ∈ defs) ∧
      ((∀ a ∈ args, xargNoMem a = true) →
        (∀ b ∈ bs, boundNoMem b = true) ∧
        (∀ a ∈ args', xargNoMem a = true))
  | [], defs, defs', args, args', bs, h => by
      simp only [bindSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, by simp, fun _ h => h, fun _ h => h, fun hnm => ⟨by simp, hnm⟩⟩
  | s :: ss, defs, defs', args, args', bs, h => by
      unfold bindSlots at h
      dsimp only at h
      cases hs : s.role with
      | read | address =>
        rw [hs] at h
        cases args with
        | nil => simp at h
        | cons a as =>
          cases hsub : bindSlots ss defs as with
          | none => simp [hsub] at h
          | some r =>
            obtain ⟨bs1, d1, a1⟩ := r
            simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hu, hd, ha', hd', hnm⟩ := bindSlots_uses_defs_nomem hsub
            refine ⟨fun u hu' => by
                      simp only [List.flatMap_cons, List.mem_append, Bound.uses] at hu'
                      rcases hu' with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (hu u h2),
                    hd, fun u h1 => List.mem_append_right _ (ha' u h1), hd', fun h0 => ?_⟩
            obtain ⟨hb1, ha1⟩ := hnm (fun x hx => h0 x (.tail _ hx))
            refine ⟨fun b hb => ?_, ha1⟩
            rcases List.mem_cons.1 hb with rfl | h1
            · have ha0 := h0 a (.head _); cases a <;> simp [xargNoMem, boundNoMem] at ha0 ⊢
            · exact hb1 b h1
      | readWrite =>
        rw [hs] at h
        cases args with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases defs with
            | nil => simp at h
            | cons x ds =>
              cases hsub : bindSlots ss ds as with
              | none => simp [hsub] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨hu, hd, ha', hd', hnm⟩ := bindSlots_uses_defs_nomem hsub
                refine ⟨fun u hu' => by
                          simp only [List.flatMap_cons, List.mem_append, Bound.uses, List.mem_singleton] at hu'
                          rcases hu' with rfl | h2; simp [xargsRegs, XArg.regs]; exact List.mem_append_right _ (hu u h2),
                        fun d hd0 => by
                          simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                          rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                        fun u h1 => List.mem_append_right _ (ha' u h1),
                        fun d h1 => .tail _ (hd' d h1), fun h0 => ?_⟩
                obtain ⟨hb1, ha1⟩ := hnm (fun x hx => h0 x (.tail _ hx))
                exact ⟨fun b hb => by rcases List.mem_cons.1 hb with rfl | h1; rfl; exact hb1 b h1, ha1⟩
          | m am =>
            cases hsub : bindSlots ss defs as with
            | none => simp [hsub] at h
            | some r =>
              obtain ⟨bs1, d1, a1⟩ := r
              simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hu, hd, ha', hd', _⟩ := bindSlots_uses_defs_nomem hsub
              exact ⟨fun u hu' => by
                       simp only [List.flatMap_cons, List.mem_append, Bound.uses] at hu'
                       rcases hu' with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (hu u h2),
                     hd, fun u h1 => List.mem_append_right _ (ha' u h1), hd',
                     fun h0 => by have := h0 (.m am) (.head _); cases this⟩
          | i w => simp at h
      | write =>
        rw [hs] at h
        cases args with
        | nil =>
          cases defs with
          | nil => simp at h
          | cons x ds =>
            cases hsub : bindSlots ss ds [] with
            | none => simp [hsub] at h
            | some r =>
              obtain ⟨bs1, d1, a1⟩ := r
              simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hu, hd, ha', hd', hnm⟩ := bindSlots_uses_defs_nomem hsub
              refine ⟨fun u hu' => by simp only [List.flatMap_cons, Bound.uses, List.nil_append] at hu'; exact hu u hu',
                      fun d hd0 => by
                        simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                        rcases hd0 with rfl | h1; exact .head _; exact .tail _ (hd d h1),
                      ha', fun d h1 => .tail _ (hd' d h1), fun h0 => ?_⟩
              obtain ⟨hb1, ha1⟩ := hnm h0
              exact ⟨fun b hb => by rcases List.mem_cons.1 hb with rfl | h1; rfl; exact hb1 b h1, ha1⟩
        | cons a as =>
          cases a with
          | m am =>
            by_cases hm : s.kinds.contains .mem
            · simp only [hm, ↓reduceIte] at h
              cases hsub : bindSlots ss defs as with
              | none => simp [hsub] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨hu, hd, ha', hd', _⟩ := bindSlots_uses_defs_nomem hsub
                exact ⟨fun u hu' => by
                         simp only [List.flatMap_cons, List.mem_append, Bound.uses] at hu'
                         rcases hu' with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (hu u h2),
                       hd, fun u h1 => List.mem_append_right _ (ha' u h1), hd',
                       fun h0 => by have := h0 (.m am) (.head _); cases this⟩
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
              cases defs with
              | nil => simp at h
              | cons x ds =>
                cases hsub : bindSlots ss ds (.m am :: as) with
                | none => simp [hsub] at h
                | some r =>
                  obtain ⟨bs1, d1, a1⟩ := r
                  simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  obtain ⟨hu, hd, ha', hd', _⟩ := bindSlots_uses_defs_nomem hsub
                  exact ⟨fun u hu' => by simp only [List.flatMap_cons, Bound.uses, List.nil_append] at hu'; exact hu u hu',
                         fun d hd0 => by
                           simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                           rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                         ha', fun d h1 => .tail _ (hd' d h1),
                         fun h0 => by have := h0 (.m am) (.head _); cases this⟩
          | r y =>
            cases defs with
            | nil => simp at h
            | cons x ds =>
              cases hsub : bindSlots ss ds (.r y :: as) with
              | none => simp [hsub] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨hu, hd, ha', hd', hnm⟩ := bindSlots_uses_defs_nomem hsub
                refine ⟨fun u hu' => by simp only [List.flatMap_cons, Bound.uses, List.nil_append] at hu'; exact hu u hu',
                        fun d hd0 => by
                          simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                          rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                        ha', fun d h1 => .tail _ (hd' d h1), fun h0 => ?_⟩
                obtain ⟨hb1, ha1⟩ := hnm h0
                exact ⟨fun b hb => by rcases List.mem_cons.1 hb with rfl | h1; rfl; exact hb1 b h1, ha1⟩
          | i w =>
            cases defs with
            | nil => simp at h
            | cons x ds =>
              cases hsub : bindSlots ss ds (.i w :: as) with
              | none => simp [hsub] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨hu, hd, ha', hd', hnm⟩ := bindSlots_uses_defs_nomem hsub
                refine ⟨fun u hu' => by simp only [List.flatMap_cons, Bound.uses, List.nil_append] at hu'; exact hu u hu',
                        fun d hd0 => by
                          simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                          rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                        ha', fun d h1 => .tail _ (hd' d h1), fun h0 => ?_⟩
                obtain ⟨hb1, ha1⟩ := hnm h0
                exact ⟨fun b hb => by rcases List.mem_cons.1 hb with rfl | h1; rfl; exact hb1 b h1, ha1⟩

private theorem bindImplicits_uses_defs_nomem :
    ∀ {is : List X86.Implicit} {defs : List VReg} {args : List (XArg VReg)} {bs : List (Bound VReg)},
      bindImplicits is defs args = some bs →
      (∀ u ∈ bs.flatMap Bound.uses, u ∈ xargsRegs args) ∧
      (∀ d ∈ bs.flatMap Bound.defs, d ∈ defs) ∧
      (∀ b ∈ bs, boundNoMem b = true)
  | [], [], [], bs, h => by simp [bindImplicits] at h; subst h; exact ⟨by simp, by simp, by simp⟩
  | [], _ :: _, _, _, h => by simp [bindImplicits] at h
  | [], [], _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, defs, args, bs, h => by
      unfold bindImplicits at h
      cases hr : i.role.reads <;> cases hw : i.role.writes <;> simp only [hr, hw] at h
      · cases h
      · cases defs with
        | nil => simp at h
        | cons x ds =>
          cases hsub : bindImplicits is ds args with
          | none => simp [hsub] at h
          | some bs1 =>
            simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hu, hd, hnm⟩ := bindImplicits_uses_defs_nomem hsub
            exact ⟨fun u hu' => by simp only [List.flatMap_cons, Bound.uses, List.nil_append] at hu'; exact hu u hu',
                   fun d hd0 => by
                     simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                     rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                   fun b hb => by rcases List.mem_cons.1 hb with rfl | h2; rfl; exact hnm b h2⟩
      · cases args with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases hsub : bindImplicits is defs as with
            | none => simp [hsub] at h
            | some bs1 =>
              simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨hu, hd, hnm⟩ := bindImplicits_uses_defs_nomem hsub
              exact ⟨fun u hu' => by
                       simp only [List.flatMap_cons, List.mem_append, Bound.uses, List.mem_singleton] at hu'
                       rcases hu' with rfl | h2; simp [xargsRegs, XArg.regs]; exact List.mem_append_right _ (hu u h2),
                     hd, fun b hb => by rcases List.mem_cons.1 hb with rfl | h2; rfl; exact hnm b h2⟩
          | _ => simp at h
      · cases args with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases defs with
            | nil => simp at h
            | cons x ds =>
              cases hsub : bindImplicits is ds as with
              | none => simp [hsub] at h
              | some bs1 =>
                simp only [hsub, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨hu, hd, hnm⟩ := bindImplicits_uses_defs_nomem hsub
                exact ⟨fun u hu' => by
                         simp only [List.flatMap_cons, List.mem_append, Bound.uses, List.mem_singleton] at hu'
                         rcases hu' with rfl | h2; simp [xargsRegs, XArg.regs]; exact List.mem_append_right _ (hu u h2),
                       fun d hd0 => by
                         simp only [List.flatMap_cons, List.mem_append, Bound.defs, List.mem_singleton] at hd0
                         rcases hd0 with rfl | h2; exact .head _; exact .tail _ (hd d h2),
                       fun b hb => by rcases List.mem_cons.1 hb with rfl | h2; rfl; exact hnm b h2⟩
          | _ => simp at h

private theorem bindRow_uses_defs_nomem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (h : bindRow o defs args = some bs) :
    (∀ u ∈ bs.flatMap Bound.uses, u ∈ xargsRegs args) ∧
    (∀ d ∈ bs.flatMap Bound.defs, d ∈ defs) ∧
    ((∀ a ∈ args, xargNoMem a = true) → ∀ b ∈ bs, boundNoMem b = true) := by
  unfold bindRow at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨bs1, d1, a1⟩, h1, bs2, h2, rfl⟩ := h
  obtain ⟨hu1, hd1, ha1, hd1', hnm1⟩ := bindSlots_uses_defs_nomem h1
  obtain ⟨hu2, hd2, hnm2⟩ := bindImplicits_uses_defs_nomem h2
  refine ⟨fun u hu => ?_, fun d hd => ?_, fun h0 b hb => ?_⟩
  · simp only [List.flatMap_append, List.mem_append] at hu
    rcases hu with h | h; exact hu1 u h; exact ha1 u (hu2 u h)
  · simp only [List.flatMap_append, List.mem_append] at hd
    rcases hd with h | h; exact hd1 d h; exact hd1' d (hd2 d h)
  · rcases List.mem_append.1 hb with hb1 | hb2
    · exact (hnm1 h0).1 b hb1
    · exact hnm2 b hb2

private theorem bindParts_uses_defs_nomem :
    ∀ {parts : List (X86.Op × List VReg × List (XArg VReg))} {bp : List (X86.Op × List (Bound VReg))},
      bindParts parts = some bp →
      (∀ u ∈ (bp.flatMap (·.2)).flatMap Bound.uses, u ∈ parts.flatMap (fun p => xargsRegs p.2.2)) ∧
      (∀ d ∈ (bp.flatMap (·.2)).flatMap Bound.defs, d ∈ parts.flatMap (·.2.1)) ∧
      ((∀ p ∈ parts, ∀ a ∈ p.2.2, xargNoMem a = true) →
        ∀ part ∈ bp, ∀ b ∈ part.2, boundNoMem b = true) ∧
      (∀ part ∈ bp, ∃ p ∈ parts, part.1 = p.1 ∧ bindRow p.1 p.2.1 p.2.2 = some part.2)
  | [], bp, h => by simp [bindParts] at h; subst h; exact ⟨by simp, by simp, by simp, by simp⟩
  | (o, defs, args) :: rest, bp, h => by
      simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        pure, Option.some.injEq] at h
      obtain ⟨_, ⟨bs, hbs, rfl⟩, bp', hbp', rfl⟩ := h
      obtain ⟨hu1, hd1, hnm1⟩ := bindRow_uses_defs_nomem hbs
      obtain ⟨hu2, hd2, hnm2, hex2⟩ := bindParts_uses_defs_nomem hbp'
      refine ⟨fun u hu => ?_, fun d hd => ?_, fun h0 part hpart => ?_, fun part hpart => ?_⟩
      · simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hu ⊢
        rcases hu with h | h; exact .inl (hu1 u h); exact .inr (hu2 u h)
      · simp only [List.flatMap_cons, List.flatMap_append, List.mem_append] at hd ⊢
        rcases hd with h | h; exact .inl (hd1 d h); exact .inr (hd2 d h)
      · rcases List.mem_cons.1 hpart with rfl | hrest
        · exact hnm1 (h0 (o, defs, args) (.head _))
        · exact hnm2 (fun p hp => h0 p (.tail _ hp)) part hrest
      · rcases List.mem_cons.1 hpart with rfl | hrest
        · exact ⟨(o, defs, args), .head _, rfl, hbs⟩
        · obtain ⟨p, hp, ho, hb⟩ := hex2 part hrest
          exact ⟨p, .tail _ hp, ho, hb⟩

private theorem mapM_loadValue_eq {ρ₁ ρ₂ : Env} :
    ∀ {ls : List (GPR × VReg)}, (∀ l ∈ ls, ρ₁[l.2]? = ρ₂[l.2]?) →
      ls.mapM (loadValue ρ₁) = ls.mapM (loadValue ρ₂)
  | [], _ => rfl
  | l :: ls, h => by
      simp only [List.mapM_cons, loadValue, h l (.head _),
        mapM_loadValue_eq (fun x hx => h x (.tail _ hx))]

/-- `execBound` depends only on `uses` and modifies only `defs`. -/
private theorem execBound_agree_frame {parts : List (X86.Op × List (Bound VReg))}
    {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (hag : ∀ u ∈ (parts.flatMap (·.2)).flatMap Bound.uses, ρ₁[u]? = ρ₂[u]?)
    (h : execBound parts ρ₁ mem ctx = some (ρ₁', mem', fl)) :
    ∃ ρ₂', execBound parts ρ₂ mem ctx = some (ρ₂', mem', fl) ∧
      (∀ u ∈ (parts.flatMap (·.2)).flatMap Bound.defs, ρ₁'[u]? = ρ₂'[u]?) ∧
      (∀ u, u ∉ (parts.flatMap (·.2)).flatMap Bound.defs → ρ₁'[u]? = ρ₁[u]? ∧ ρ₂'[u]? = ρ₂[u]?) := by
  unfold execBound at h ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _, hguard, ⟨core, fl'⟩, hrows, rfl, rfl, rfl⟩ := h
  obtain ⟨hL, hR, _⟩ := placeParts_loads_reads hplace
  have hrm : p.reads.reverse.map Prod.fst = (parts.flatMap (·.2)).flatMap Bound.defs := by
    rw [List.map_reverse, hR]; simp
  have hvals2 : p.loads.mapM (loadValue ρ₂) = some vals := by
    rw [← mapM_loadValue_eq (ρ₁ := ρ₁) (ρ₂ := ρ₂)]; exact hvals
    intro l hl
    rcases hL l hl with hnil | hu
    · simp at hnil
    · exact hag l.2 hu
  refine ⟨readBack core ρ₂ p.reads.reverse, ?_, ?_, ?_⟩
  · simp only [bind, hplace, Option.bind_some, hvals2, hguard, hrows, pure]
  · intro u hu
    exact readBack_agree (.inl (by rw [hrm]; exact hu))
  · intro u hu
    have hnm : u ∉ p.reads.reverse.map Prod.fst := by rw [hrm]; exact hu
    exact ⟨readBack_not_mem hnm, readBack_not_mem hnm⟩

/-- A non-memory `X86.Arg` loads identically regardless of `core.memory`. -/
private theorem arg_load_noMem {a : X86.Arg} (hnm : !a.isMem = true) (core : X86.Core) (mem₂ : Memory) (w : X86.Width) :
    a.load { core with memory := mem₂ } w = a.load core w := by
  cases a <;> simp [X86.Arg.isMem, X86.Arg.load, X86.Core.readReg] at hnm ⊢

private theorem readSlots_noMem :
    ∀ {ss : List X86.Slot} {args : List X86.Arg}, (∀ a ∈ args, !a.isMem = true) →
      ∀ (core : X86.Core) (mem₂ : Memory),
        X86.readSlots { core with memory := mem₂ } ss args = X86.readSlots core ss args
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | s :: ss, a :: args, hnm, core, mem₂ => by
      simp only [X86.readSlots]
      cases s.role <;>
        simp [arg_load_noMem (hnm a (.head _)), readSlots_noMem (fun x hx => hnm x (.tail _ hx))]
      · cases a <;> rfl

private theorem writeReg_with_mem (core : X86.Core) (mem₂ : Memory) (w : X86.Width) (r : GPR) (v : Word) :
    ({ core with memory := mem₂ } : X86.Core).writeReg w r v = { core.writeReg w r v with memory := mem₂ } := by
  cases core; cases w <;> rfl

private theorem readImplicits_noMem (core : X86.Core) (mem₂ : Memory) (is : List X86.Implicit) :
    X86.readImplicits { core with memory := mem₂ } is = X86.readImplicits core is := rfl

private theorem writeSlots_noMem :
    ∀ {ss : List X86.Slot} {args : List X86.Arg} {res : List Word},
      (∀ a ∈ args, !a.isMem = true) →
      ∀ (before core : X86.Core) (mem₂ : Memory),
        X86.writeSlots { before with memory := mem₂ } { core with memory := mem₂ } ss args res =
          (X86.writeSlots before core ss args res).map fun c' => { c' with memory := mem₂ }
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | s :: ss, a :: args, res, hnm, before, core, mem₂ => by
      simp only [X86.writeSlots]
      cases s.role with
      | read | address => exact writeSlots_noMem (fun x hx => hnm x (.tail _ hx)) before core mem₂
      | write | readWrite =>
        have ha := hnm a (.head _)
        cases a with
        | mem _ => simp [X86.Arg.isMem] at ha
        | reg r =>
          simp only [X86.Arg.store, bind, Except.bind, writeReg_with_mem]
          exact writeSlots_noMem (fun x hx => hnm x (.tail _ hx)) before (core.writeReg s.width r (res.headD 0)) mem₂
        | xmm _ | imm _ =>
          simp only [X86.Arg.store, bind, Except.bind]
          exact writeSlots_noMem (fun x hx => hnm x (.tail _ hx)) before core mem₂

private theorem writeImplicits_noMem :
    ∀ {is : List X86.Implicit} {res : List Word} (core : X86.Core) (mem₂ : Memory),
      X86.writeImplicits { core with memory := mem₂ } is res =
        { X86.writeImplicits core is res with memory := mem₂ }
  | [], _, _, _ => rfl
  | i :: is, res, core, mem₂ => by
      simp only [X86.writeImplicits]
      cases i.role.writes
      · exact writeImplicits_noMem core mem₂
      · rw [writeReg_with_mem]; exact writeImplicits_noMem (core.writeReg i.width i.reg (res.headD 0)) mem₂

private theorem execRow_noMem {o : X86.Op} {args : List X86.Arg}
    (hstack : (X86.desc o).stack = .none) (hvec : (X86.desc o).vecSem = none)
    (hnm : ∀ a ∈ args, !a.isMem = true)
    (core : X86.Core) (mem₂ : Memory) (fl : X86.ByteEval.Flags) :
    execRow o args { core with memory := mem₂ } fl =
      (execRow o args core fl).map fun (c', fl') => ({ c' with memory := mem₂ }, fl') := by
  simp only [execRow, X86.Op.exec, X86.Op.run, X86.Op.inputs, X86.Op.stage, hvec, hstack,
    readSlots_noMem hnm, readImplicits_noMem]
  cases hread : X86.readSlots core (X86.desc o).slots args with
  | error e => rfl
  | ok vs =>
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure]
    cases hsem : (X86.desc o).sem ⟨vs ++ X86.readImplicits core (X86.desc o).implicit,
        fl.restrict (X86.desc o).flagsIn⟩ with
    | error e => rfl
    | ok out =>
      dsimp only
      rw [writeSlots_noMem hnm]
      cases hws : X86.writeSlots core core (X86.desc o).slots args out.results with
      | error e => rfl
      | ok c1 =>
        simp only [Except.map, writeImplicits_noMem]; rfl

private theorem execRows_noMem :
    ∀ {margs : List (X86.Op × List X86.Arg)} {core core' : X86.Core} {fl fl' : X86.ByteEval.Flags},
      (∀ m ∈ margs, (X86.desc m.1).stack = .none ∧ (X86.desc m.1).vecSem = none ∧ ∀ a ∈ m.2, !a.isMem = true) →
      margs.foldlM rowStep (core, fl) = some (core', fl') →
      core'.memory = core.memory ∧
      ∀ mem₂, margs.foldlM rowStep ({ core with memory := mem₂ }, fl) =
        some ({ core' with memory := mem₂ }, fl')
  | [], core, core', fl, fl', _, h => by
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ => rfl⟩
  | m :: ms, core, core', fl, fl', hall, h => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c1, fl1⟩, hstep, hrest⟩ := h
      obtain ⟨hst, hvc, hnm⟩ := hall m (.head _)
      have hstep' := execRow_noMem hst hvc hnm core core.memory fl
      have h1 : execRow m.1 m.2 core fl = some (c1, fl1) := hstep
      have hc1mem : c1.memory = core.memory := by
        have hcoreEq : ({ core with memory := core.memory } : X86.Core) = core := by cases core; rfl
        rw [hcoreEq, h1] at hstep'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep'
        simpa using congrArg X86.Core.memory hstep'.1
      obtain ⟨hmem', hrest'⟩ := execRows_noMem (fun x hx => hall x (.tail _ hx)) hrest
      refine ⟨hmem'.trans hc1mem, fun mem₂ => ?_⟩
      simp only [List.foldlM_cons, bind]
      have hs2 : rowStep ({ core with memory := mem₂ }, fl) m = some ({ c1 with memory := mem₂ }, fl1) := by
        change execRow m.1 m.2 { core with memory := mem₂ } fl = some ({ c1 with memory := mem₂ }, fl1)
        rw [execRow_noMem hst hvc hnm core mem₂ fl, h1]; rfl
      rw [hs2]; exact hrest' mem₂

/-- A `chainSpliceOk` `.chain` instruction never modifies memory and executes
identically under any memory `mem₂`. -/
theorem chain_exec_mem_indep {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) {ρ ρ' : Env} {mem₁ mem₁' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem₁ ctx (.chain parts) = some (ρ', mem₁')) :
    mem₁' = mem₁ ∧ ∀ mem₂, Inst.exec ρ mem₂ ctx (.chain parts) = some (ρ', mem₂) := by
  unfold chainSpliceOk at hok
  cases hbp : bindParts parts with
  | none => simp [hbp] at hok
  | some bp =>
    simp only [hbp, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, hcr⟩, hvec⟩, _⟩, _⟩, _⟩, _⟩ := hok
    unfold chainRowsOk at hcr
    simp only [Bool.and_eq_true, List.all_eq_true] at hcr
    obtain ⟨⟨_, _⟩, hrows⟩ := hcr
    have hpartInfo : ∀ p ∈ parts, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧
        ∀ a ∈ p.2.2, xargNoMem a = true := by
      intro p hp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
      have hzi : (parts[idx], idx) ∈ parts.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hidx]
      have hr := hrows _ hzi
      simp only [beq_iff_eq] at hr
      have hv := hvec _ hp
      simp only [Option.isNone_iff_eq_none] at hv
      exact ⟨hr.1.1.2, hv.1, fun a ha => by have := hr.2 a ha; cases a <;> simp [xargNoMem] at this ⊢⟩
    obtain ⟨_, _, hbpnm, hbpex⟩ := bindParts_uses_defs_nomem hbp
    have hbnm := hbpnm (fun p hp => (hpartInfo p hp).2.2)
    simp only [Inst.exec, bind, hbp, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h ⊢
    obtain ⟨⟨ρ1, m1, fl1⟩, heb, rfl, rfl⟩ := h
    unfold execBound at heb
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at heb
    obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := heb
    obtain ⟨_, _, hmargs⟩ := placeParts_loads_reads hplace
    have hmall : ∀ m ∈ margs, (X86.desc m.1).stack = .none ∧ (X86.desc m.1).vecSem = none ∧
        ∀ a ∈ m.2, !a.isMem = true := by
      intro m hm
      rcases hmargs hbnm m hm with hnil | ⟨hmnm, part, hpart, hmo⟩
      · simp at hnil
      · obtain ⟨q, hq, hqo, _⟩ := hbpex part hpart
        obtain ⟨hst, hvc, _⟩ := hpartInfo q hq
        rw [hmo, hqo]; exact ⟨hst, hvc, hmnm⟩
    obtain ⟨hcmem, hrun2⟩ := execRows_noMem hmall hrun
    refine ⟨hcmem, fun mem₂ => ?_⟩
    refine ⟨(readBack core ρ p.reads.reverse, mem₂, fl'), ?_, rfl, rfl⟩
    unfold execBound
    simp only [bind, hplace, Option.bind_some, hvals, hguard]
    change (margs.foldlM rowStep ({ registers := loadRegisters ctx vals, memory := mem₂ }, {})).bind _ = _
    rw [hrun2 mem₂]
    simp [pure, readBack, X86.Core.readReg]

/-- Any `Inst.execXmm` depends only on `i.uses` and modifies only `i.defs`:
given two environments agreeing on `i.uses`, `i` succeeds on both with the same
XMMs and memory, leaving every `u ∉ i.defs` unchanged and writing identical
values wherever it writes. -/
theorem inst_exec_agree_frame {i : Inst VReg}
    {ρ₁ ρ₂ ρ₁' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (hag : ∀ u ∈ i.uses, ρ₁[u]? = ρ₂[u]?)
    {ext : ExternSpec.ExternEnv} (h : Inst.execXmm ρ₁ xmms mem ctx i ext = some (ρ₁', xmms', mem')) :
    ∃ ρ₂', Inst.execXmm ρ₂ xmms mem ctx i ext = some (ρ₂', xmms', mem') ∧
      (∀ (u : VReg), ρ₁'[u]? = ρ₂'[u]? ∨ (ρ₁'[u]? = ρ₁[u]? ∧ ρ₂'[u]? = ρ₂[u]?)) ∧
      (∀ (u : VReg), u ∉ i.defs → ρ₁'[u]? = ρ₁[u]? ∧ ρ₂'[u]? = ρ₂[u]?) := by
  cases i with
  | op o defs args =>
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), Option.map_eq_some_iff] at h
    obtain ⟨⟨ρ1, m1⟩, hex, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨bs, hbs, ⟨ρ2, m2, fl⟩, heb, rfl, rfl⟩ := hex
    obtain ⟨hu, hd, _⟩ := bindRow_uses_defs_nomem hbs
    obtain ⟨ρ₂', heb2, hdef, hfr⟩ := execBound_agree_frame (ρ₂ := ρ₂)
      (fun u hu' => hag u (by simp only [Inst.uses]; exact hu u (by simpa using hu'))) heb
    refine ⟨ρ₂', ?_, ?_, ?_⟩
    · rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)]
      have hex2 : Inst.exec ρ₂ mem ctx (.op o defs args) ext = some (ρ₂', m2) := by
        simp only [Inst.exec, bind, hbs, Option.bind_some, heb2, pure]
      rw [hex2]; rfl
    · intro u
      by_cases hm : u ∈ bs.flatMap Bound.defs
      · exact .inl (hdef u (by simpa using hm))
      · exact .inr (hfr u (by simpa using hm))
    · intro u hu'
      exact hfr u (fun hm => hu' (hd u (by simpa using hm)))
  | fused p pargs q defs cargs =>
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), Option.map_eq_some_iff] at h
    obtain ⟨⟨ρ1, m1⟩, hex, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨pb, hpb, qb, hqb, ⟨ρ2, m2, fl⟩, heb, rfl, rfl⟩ := hex
    obtain ⟨hup, hdp, _⟩ := bindRow_uses_defs_nomem hpb
    obtain ⟨huq, hdq, _⟩ := bindRow_uses_defs_nomem hqb
    obtain ⟨ρ₂', heb2, hdef, hfr⟩ := execBound_agree_frame (ρ₂ := ρ₂)
      (fun u hu' => hag u (by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.mem_append] at hu'
        simp only [Inst.uses, List.mem_append]
        rcases hu' with h1 | h2
        · exact .inl (hup u h1)
        · exact .inr (huq u h2))) heb
    refine ⟨ρ₂', ?_, ?_, ?_⟩
    · rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)]
      have hex2 : Inst.exec ρ₂ mem ctx (.fused p pargs q defs cargs) ext = some (ρ₂', m2) := by
        simp only [Inst.exec, bind, hpb, hqb, Option.bind_some, heb2, pure]
      rw [hex2]; rfl
    · intro u
      by_cases hm : u ∈ ([(p, pb), (q, qb)].flatMap (·.2)).flatMap Bound.defs
      · exact .inl (hdef u hm)
      · exact .inr (hfr u hm)
    · intro u hu'
      refine hfr u fun hm => hu' ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact absurd (hdp u h1) (by simp)
      · exact hdq u h2
  | chain parts =>
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), Option.map_eq_some_iff] at h
    obtain ⟨⟨ρ1, m1⟩, hex, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨bp, hbp, ⟨ρ2, m2, fl⟩, heb, rfl, rfl⟩ := hex
    obtain ⟨hu, hd, _, _⟩ := bindParts_uses_defs_nomem hbp
    obtain ⟨ρ₂', heb2, hdef, hfr⟩ := execBound_agree_frame (ρ₂ := ρ₂)
      (fun u hu' => hag u (by simp only [Inst.uses]; exact hu u hu')) heb
    refine ⟨ρ₂', ?_, ?_, ?_⟩
    · rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)]
      have hex2 : Inst.exec ρ₂ mem ctx (.chain parts) ext = some (ρ₂', m2) := by
        simp only [Inst.exec, bind, hbp, Option.bind_some, heb2, pure]
      rw [hex2]; rfl
    · intro u
      by_cases hm : u ∈ (bp.flatMap (·.2)).flatMap Bound.defs
      · exact .inl (hdef u hm)
      · exact .inr (hfr u hm)
    · intro u hu'
      exact hfr u (fun hm => hu' (hd u hm))
  | move x a =>
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), Option.map_eq_some_iff] at h
    obtain ⟨⟨ρ1, m1⟩, hex, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨v, hv, rfl, rfl⟩ := hex
    have hv2 : ρ₂[a]? = some v := (hag a (by simp [Inst.uses])).symm.trans hv
    refine ⟨ρ₂.insert x v, ?_, ?_, ?_⟩
    · rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e)]
      have hex2 : Inst.exec ρ₂ mem ctx (.move x a) ext = some (ρ₂.insert x v, mem) := by
        simp only [Inst.exec, bind, hv2, Option.bind_some, pure]
      rw [hex2]; rfl
    · intro u
      by_cases hxu : x = u
      · subst hxu; left; simp
      · right; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hxu]
    · intro u hu
      have hxu : x ≠ u := fun e => hu (by simp [Inst.defs, e])
      rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hxu]
  | zero x =>
    simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h ⊢
    obtain ⟨⟨c0, fl0⟩, h0, rfl, rfl, rfl⟩ := h
    refine ⟨ρ₂.insert x (c0.readReg .rax), ⟨(c0, fl0), h0, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro u
      by_cases hxu : x = u
      · subst hxu; left; simp
      · right; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hxu]
    · intro u hu
      have hxu : x ≠ u := fun e => hu (by simp [Inst.defs, e])
      rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hxu]
  | vec16 vop dst src1 src2 =>
    have hdst : evalAmode ρ₁ ctx dst = evalAmode ρ₂ ctx dst :=
      evalAmode_agree (a := dst) (fun u hu => hag u (by simp [Inst.uses, hu]))
    have hs1 : src1.mapM (evalAmode ρ₁ ctx) = src1.mapM (evalAmode ρ₂ ctx) := by
      cases src1 with
      | none => rfl
      | some a => simp [Option.mapM, evalAmode_agree (a := a) (fun u hu => hag u (by simp [Inst.uses, hu]))]
    have hs2 : src2.mapM (evalAmode ρ₁ ctx) = src2.mapM (evalAmode ρ₂ ctx) := by
      cases src2 with
      | none => rfl
      | some a => simp [Option.mapM, evalAmode_agree (a := a) (fun u hu => hag u (by simp [Inst.uses, hu]))]
    simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h ⊢
    obtain ⟨d, hd, s1, h1, s2, h2, m', hm', rfl, rfl, rfl⟩ := h
    exact ⟨ρ₂, ⟨d, hdst ▸ hd, s1, hs1 ▸ h1, s2, hs2 ▸ h2, m', hm', rfl, rfl, rfl⟩,
      fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | vec vi =>
    cases vi with
    | vload128 d src =>
      have hsrc := evalAmode_agree (a := src) (ctx := ctx) (fun u hu => hag u (by simp [Inst.uses, VecInst.uses, hu]))
      simp only [Inst.execXmm, VecInst.exec, hsrc, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, ha, hrest⟩ := h
      cases hr : mem.read128? a with
      | error _ => simp [hr] at hrest
      | ok v =>
        simp only [hr, pure, Option.some.injEq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl, rfl⟩ := hrest
        exact ⟨ρ₂, ⟨a, ha, by simp [hr, pure]⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vstore128 dst s =>
      have hdst := evalAmode_agree (a := dst) (ctx := ctx) (fun u hu => hag u (by simp [Inst.uses, VecInst.uses, hu]))
      simp only [Inst.execXmm, VecInst.exec, hdst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, ha, v, hv, hrest⟩ := h
      cases hw : mem.write128? a v with
      | error _ => simp [hw] at hrest
      | ok m' =>
        simp only [hw, pure, Option.some.injEq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl, rfl⟩ := hrest
        exact ⟨ρ₂, ⟨a, ha, v, hv, by simp [hw, pure]⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vzero d =>
      simp only [Inst.execXmm, VecInst.exec] at h ⊢
      injection h with h'; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨ρ₂, rfl, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vmov d s | vshift _ d _ | vpshufd d s _ =>
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      exact ⟨ρ₂, ⟨v, hv, rfl, rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vbin _ d s =>
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := h
      exact ⟨ρ₂, ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vmovdFromGpr d src | vmovqFromGpr d src =>
      have hsrc : ρ₁[src]? = ρ₂[src]? := hag src (by simp [Inst.uses, VecInst.uses])
      simp only [Inst.execXmm, VecInst.exec, hsrc, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      exact ⟨ρ₂, ⟨w, hw, rfl, rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    | vmovdToGpr dst s | vmovqToGpr dst s | vpmovmskb dst s =>
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      refine ⟨ρ₂.insert dst _, ⟨v, hv, rfl, rfl, rfl⟩, ?_, ?_⟩
      · intro u
        by_cases hdu : dst = u
        · subst hdu; left; simp
        · right; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hdu]
      · intro u hu
        have hdu : dst ≠ u := fun e => hu (by simp [Inst.defs, VecInst.defs, e])
        rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hdu]
  | call f vs rs =>
    simp [Inst.execXmm] at h
  | externCall k args rets =>
    have hread : ∀ (xs : List VReg), (∀ u ∈ xs, ρ₁[u]? = ρ₂[u]?) → xs.mapM (fun x => ρ₁[x]?) = xs.mapM (fun x => ρ₂[x]?) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro hxs
          have hx0 := hxs x List.mem_cons_self
          have htl := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          simp only [List.mapM_cons, hx0, bind] at htl ⊢
          cases ρ₂[x]? <;> simp [htl]
    have hbp : ∀ ps vs (r1 r2 r1' : Env), Lir.bindParams r1 ps vs = some r1' →
        ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧
          (∀ (u : VReg), r1'[u]? = r2'[u]? ∨ (r1'[u]? = r1[u]? ∧ r2'[u]? = r2[u]?)) ∧
          (∀ (u : VReg), u ∉ ps → r1'[u]? = r1[u]? ∧ r2'[u]? = r2[u]?) := by
      intro ps; induction ps with
      | nil =>
          intro vs r1 r2 r1' hb
          cases vs with
          | nil =>
              simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb
              exact ⟨r2, rfl, fun _ => .inr ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
          | cons _ _ => simp [Lir.bindParams] at hb
      | cons p ps ih =>
          intro vs r1 r2 r1' hb
          cases vs with
          | nil => simp [Lir.bindParams] at hb
          | cons v vs =>
              obtain ⟨r2', hb2, hdef, hfr⟩ := ih vs (r1.insert p v) (r2.insert p v) r1' hb
              refine ⟨r2', hb2, fun u => ?_, fun u hu => ?_⟩
              · rcases hdef u with he | ⟨h1, h2⟩
                · exact .inl he
                · by_cases hpu : p = u
                  · subst hpu; left; rw [h1, h2]; simp
                  · right; rw [h1, h2, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
                    simp [beq_false_of_ne hpu]
              · simp only [List.mem_cons, not_or] at hu
                obtain ⟨h1, h2⟩ := hfr u hu.2
                rw [h1, h2, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
                simp [beq_false_of_ne (Ne.symm hu.1)]
    have hrEq := hread args (fun u hu => hag u (by simpa [Inst.uses] using hu))
    simp only [Inst.execXmm, hrEq, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨op, hop, u, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1', hbp1, rfl, rfl, rfl⟩ := h
    obtain ⟨ρ2', hbp2, hdef, hfr⟩ := hbp rets retVals ρ₁ ρ₂ ρ1' hbp1
    exact ⟨ρ2', ⟨op, hop, u, hguard, argVals, hargs, (retVals, m'), hk, ρ2', hbp2, rfl, rfl, rfl⟩, hdef,
      fun u hu => hfr u (by simpa [Inst.defs] using hu)⟩

private theorem inst_exec_envEq {D : List VReg} {i : Inst VReg}
    {ρ₁ ρ₂ ρ₁' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (heq : EnvEq D ρ₁ ρ₂) (havoid : ∀ u ∈ i.uses, u ∉ D)
    {ext : ExternSpec.ExternEnv} (h : Inst.execXmm ρ₁ xmms mem ctx i ext = some (ρ₁', xmms', mem')) :
    ∃ ρ₂', Inst.execXmm ρ₂ xmms mem ctx i ext = some (ρ₂', xmms', mem') ∧ EnvEq D ρ₁' ρ₂' := by
  obtain ⟨ρ₂', h2, hdef, _⟩ := inst_exec_agree_frame (fun u hu => heq u (havoid u hu)) h
  refine ⟨ρ₂', h2, fun u hu => ?_⟩
  rcases hdef u with he | ⟨h1, h2'⟩
  · exact he
  · rw [h1, h2']; exact heq u hu

private theorem execXmmSeq_envEq {D : List VReg} :
    ∀ {is : List (Inst VReg)} {ρ₁ ρ₂ ρ₁' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
      {ext : ExternSpec.ExternEnv},
      EnvEq D ρ₁ ρ₂ → (∀ i ∈ is, ∀ u ∈ i.uses, u ∉ D) →
      execXmmSeq ρ₁ xmms mem ctx is ext = some (ρ₁', xmms', mem') →
      ∃ ρ₂', execXmmSeq ρ₂ xmms mem ctx is ext = some (ρ₂', xmms', mem') ∧ EnvEq D ρ₁' ρ₂'
  | [], _, ρ₂, _, _, _, _, _, _, _, heq, _, h => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ρ₂, rfl, heq⟩
  | i :: is, ρ₁, ρ₂, ρ₁', xmms, xmms', mem, mem', ctx, ext, heq, havoid, h => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρm, xmm, mm⟩, h1, hrest⟩ := h
      obtain ⟨ρm2, h1', heqm⟩ := inst_exec_envEq heq (havoid i (.head _)) h1
      obtain ⟨ρ₂', hrest', heq'⟩ := execXmmSeq_envEq heqm (fun j hj => havoid j (.tail _ hj)) hrest
      exact ⟨ρ₂', by simp [execXmmSeq, bind, h1', hrest'], heq'⟩

private theorem regsDisjoint_mem {xs ys : List VReg} (h : regsDisjoint xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true'] at h
  intro x hx hmy
  have := h x hx
  rw [List.contains_iff_mem.2 hmy] at this
  cases this

/-! ## 3. Commutation lemmas (`commute_chain_hoist`, `commute_sink_zero_chain`) -/

/-- A memory-free, stack-free, non-SIMD defining instruction (`isRegOnlyHoist`)
never modifies memory and executes identically under any memory `mem₂`. -/
theorem regOnly_exec_mem_indep {i : Inst VReg} (hro : isRegOnlyHoist i = true)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem₁ mem₁' : Memory} {ctx : Word}
    (h : Inst.execXmm ρ xmms mem₁ ctx i = some (ρ', xmms', mem₁')) :
    mem₁' = mem₁ ∧ ∀ mem₂, Inst.execXmm ρ xmms mem₂ ctx i = some (ρ', xmms', mem₂) := by
  cases i with
  | move dst src =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, fun mem₂ => ⟨v, hv, by simp⟩⟩
  | zero x =>
      simp only [Inst.execXmm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨core, fl⟩, hrun, rfl, rfl, rfl⟩ := h
      have hmall : ∀ m ∈ [(zeroRow, [X86.Arg.reg .rax, X86.Arg.reg .rax])],
          (X86.desc m.1).stack = .none ∧ (X86.desc m.1).vecSem = none ∧
          ∀ a ∈ m.2, !a.isMem = true := by
        intro m hm; simp only [List.mem_singleton] at hm; subst hm
        refine ⟨rfl, rfl, ?_⟩
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
      obtain ⟨hcmem, hrun2⟩ := execRows_noMem hmall hrun
      refine ⟨hcmem, fun mem₂ => ⟨({ core with memory := mem₂ }, fl), ?_, rfl, rfl, rfl⟩⟩
      exact hrun2 mem₂
  | op o defs args =>
      cases defs with
      | nil => simp [isRegOnlyHoist] at hro
      | cons d ds =>
          simp only [isRegOnlyHoist, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
            List.all_eq_true, Bool.not_eq_true'] at hro
          obtain ⟨⟨hst, hvc⟩, hargs⟩ := hro
          have hnm : ∀ a ∈ args, xargNoMem a = true := fun a ha => by
            have := hargs a ha; cases a <;> simp [isMemArg, xargNoMem] at this ⊢
          simp only [Inst.execXmm, bind, Option.bind_eq_some_iff,
            pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨bs, hbs, ⟨ρ2, m2, fl2⟩, heb, rfl, rfl, rfl⟩ := h
          obtain ⟨_, _, hbnm⟩ := bindRow_uses_defs_nomem hbs
          have hbnm' := hbnm hnm
          unfold execBound at heb
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at heb
          obtain ⟨⟨margs, p⟩, hplace, vals, hvals, _, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := heb
          obtain ⟨_, _, hmargs⟩ := placeParts_loads_reads hplace
          have hmall : ∀ m ∈ margs, (X86.desc m.1).stack = .none ∧ (X86.desc m.1).vecSem = none ∧
              ∀ a ∈ m.2, !a.isMem = true := by
            intro m hm
            rcases hmargs (by intro part hp b hb; simp only [List.mem_singleton] at hp; subst hp; exact hbnm' b hb) m hm with hnil | ⟨hmnm, part, hp, hmo⟩
            · simp at hnil
            · simp only [List.mem_singleton] at hp; subst hp
              rw [hmo]; exact ⟨hst, hvc, hmnm⟩
          obtain ⟨hcmem, hrun2⟩ := execRows_noMem hmall hrun
          refine ⟨hcmem, fun mem₂ => ⟨bs, hbs, (readBack core ρ p.reads.reverse, mem₂, fl'), ?_, rfl, rfl, rfl⟩⟩
          unfold execBound
          simp only [bind, hplace, Option.bind_some, hvals, hguard]
          change (margs.foldlM rowStep ({ registers := loadRegisters ctx vals, memory := mem₂ }, {})).bind _ = _
          rw [hrun2 mem₂]
          simp [pure, readBack, X86.Core.readReg]
  | fused _ _ _ _ _ | chain _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ => simp [isRegOnlyHoist] at hro

/-- A pure store (`defs = []`) commutes right past a memory-free instruction `i`
(`isRegOnlyHoist i`) whenever `i.defs` is disjoint from `s.uses`. -/
theorem commute_store_regOnly {s i : Inst VReg}
    (hs : isPureStore s = true) (hro : isRegOnlyHoist i = true)
    (hdisj : regsDisjoint i.defs s.uses = true)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx [s, i] = some (ρ', xmms', mem')) :
    ∃ ρ'', execXmmSeq ρ xmms mem ctx [i, s] = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ'' := by
  have hD := regsDisjoint_mem hdisj
  have hsDefs : s.defs = [] := by
    cases s with
    | op o ds as => cases ds <;> simp [isPureStore, Inst.defs] at hs ⊢
    | _ => simp [isPureStore] at hs
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hs1, ⟨ρ2, xm2, m2⟩, hi1, rfl, rfl, rfl⟩ := h
  have hρ1 : ∀ (u : VReg), ρ1[u]? = ρ[u]? := by
    obtain ⟨_, _, _, hfr⟩ := inst_exec_agree_frame (ρ₂ := ρ) (fun _ _ => rfl) hs1
    intro u; exact (hfr u (by simp [hsDefs])).1
  obtain ⟨hmem1, himem⟩ := regOnly_exec_mem_indep hro hi1
  rw [hmem1] at hi1 ⊢
  have hi_mem : Inst.execXmm ρ1 xm1 mem ctx i = some (ρ2, xm2, mem) := himem mem
  obtain ⟨ρi, hi2, hidef, hifr⟩ := inst_exec_agree_frame (ρ₂ := ρ) (fun u _ => hρ1 u) hi_mem
  have hxm1 : xm1 = xmms := by
    have hnvS : ∀ v, s ≠ .vec v := fun v e => by subst e; simp [isPureStore] at hs
    have hn16S : ∀ vop d s1 s2, s ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isPureStore] at hs
    have hnkS : ∀ k a r, s ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isPureStore] at hs
    rw [execXmm_nonvec hnvS hn16S hnkS, Option.map_eq_some_iff] at hs1
    obtain ⟨⟨_, _⟩, _, he⟩ := hs1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  have hxm2 : xm2 = xmms := by
    have hnvI : ∀ v, i ≠ .vec v := fun v e => by subst e; simp [isRegOnlyHoist] at hro
    have hn16I : ∀ vop d s1 s2, i ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isRegOnlyHoist] at hro
    have hnkI : ∀ k a r, i ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isRegOnlyHoist] at hro
    rw [execXmm_nonvec hnvI hn16I hnkI, Option.map_eq_some_iff] at hi2
    obtain ⟨⟨_, _⟩, _, he⟩ := hi2; simp only [Prod.mk.injEq] at he; exact he.2.1.symm.trans hxm1
  rw [hxm1] at hs1 hi2
  rw [hxm2] at hi2 ⊢
  have hagreeS : ∀ u ∈ s.uses, ρ[u]? = ρi[u]? := fun u hu => by
    have hni : u ∉ i.defs := fun hm => hD u hm hu
    exact (hifr u hni).2.symm
  obtain ⟨ρs, hs2, _, hsfr⟩ := inst_exec_agree_frame (ρ₂ := ρi) hagreeS hs1
  refine ⟨ρs, ?_, fun u _ => ?_⟩
  · simp [execXmmSeq, bind, hi2, hs2]
  · rw [(hsfr u (by simp [hsDefs])).2]
    rcases hidef u with he | ⟨hia, hib⟩
    · exact he
    · rw [hia, hib]; exact hρ1 u

/-- Commute a memory-free instruction `i` (`isRegOnlyHoist i`) left past a list of pure stores
whose uses are disjoint from `i.defs`. -/
theorem commute_sink_regOnly {i : Inst VReg} (hro : isRegOnlyHoist i = true) :
    ∀ {sink : List (Inst VReg)} {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
      (∀ s ∈ sink, isPureStore s = true) →
      regsDisjoint i.defs (sink.flatMap Inst.uses) = true →
      execXmmSeq ρ xmms mem ctx (sink ++ [i]) = some (ρ', xmms', mem') →
      ∃ ρ'', execXmmSeq ρ xmms mem ctx (i :: sink) = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ''
  | [], _, ρ', _, _, _, _, _, _, _, h => ⟨ρ', h, EnvEq.refl [] _⟩
  | s :: rest, ρ, ρ', xmms, xmms', mem, mem', ctx, hst, hdisj, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, hs1, hrest⟩ := h
      have hD := regsDisjoint_mem hdisj
      have hdisjS : regsDisjoint i.defs s.uses = true := by
        simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
        intro d hd
        cases hc : s.uses.contains d with
        | false => rfl
        | true => exact absurd (by simp [List.contains_iff_mem.1 hc]) (hD d hd)
      have hdisjR : regsDisjoint i.defs (rest.flatMap Inst.uses) = true := by
        simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
        intro d hd
        cases hc : (rest.flatMap Inst.uses).contains d with
        | false => rfl
        | true => exact absurd (by simp [List.contains_iff_mem.1 hc]) (hD d hd)
      obtain ⟨ρ2, hrec, heq2⟩ := commute_sink_regOnly hro (fun x hx => hst x (.tail _ hx)) hdisjR hrest
      have hsplit : (i :: rest : List (Inst VReg)) = [i] ++ rest := rfl
      rw [hsplit] at hrec
      obtain ⟨ρm, xmm, mm, hi, hrest2⟩ := execXmmSeq_append_inv hrec
      have hsi : execXmmSeq ρ xmms mem ctx [s, i] = some (ρm, xmm, mm) := by
        simp only [execXmmSeq, bind, hs1, Option.bind_some]; exact hi
      obtain ⟨ρm', his, heqm⟩ := commute_store_regOnly (hst s (.head _)) hro hdisjS hsi
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at his
      obtain ⟨⟨ρi, xmi, mi⟩, hi', ⟨ρs, xms, ms⟩, hs', rfl, rfl, rfl⟩ := his
      obtain ⟨ρ'', hrest3, heq3⟩ := execXmmSeq_envEq heqm (fun _ _ _ _ => by simp) hrest2
      exact ⟨ρ'', by simp [execXmmSeq, bind, hi', hs', hrest3], heq2.trans heq3⟩

/-- A memory-free chain commutes right past an independent simple instruction `i`. -/
private theorem commute_chain_one {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) {i : Inst VReg}
    (hcan : canHoistBefore (Inst.uses (.chain parts)) (Inst.defs (.chain parts)) i = true)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx [.chain parts, i] = some (ρ', xmms', mem')) :
    ∃ ρ'', execXmmSeq ρ xmms mem ctx [i, .chain parts] = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ'' := by
  simp only [canHoistBefore, Bool.and_eq_true] at hcan
  obtain ⟨⟨⟨hsimp, _⟩, hdisjU⟩, hdisjD⟩ := hcan
  have hU := regsDisjoint_mem hdisjU
  have hD := regsDisjoint_mem hdisjD
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hc1, ⟨ρ2, xm2, m2⟩, hi1, rfl, rfl, rfl⟩ := h
  have hnvC : ∀ v, (Inst.chain parts : Inst VReg) ≠ .vec v := fun _ e => by cases e
  have hn16C : ∀ vop d s1 s2, (Inst.chain parts : Inst VReg) ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by cases e
  rw [execXmm_nonvec hnvC hn16C, Option.map_eq_some_iff] at hc1
  obtain ⟨⟨ρ1', m1'⟩, hc1', heq1⟩ := hc1
  simp only [Prod.mk.injEq] at heq1
  obtain ⟨h11, h12, h13⟩ := heq1
  cases h11.symm; cases h12.symm; cases h13.symm
  obtain ⟨hmem1, hcmem⟩ := chain_exec_mem_indep hok hc1'
  cases hmem1
  -- Frame of c1: ρ1 agrees with ρ outside c1.defs
  have hfrC : ∀ u, u ∉ (Inst.chain parts).defs → ρ1[u]? = ρ[u]? := by
    obtain ⟨_, _, _, hfr⟩ := inst_exec_agree_frame (i := .chain parts) (ρ₁ := ρ) (ρ₂ := ρ)
      (xmms := xmms) (mem := mem) (ctx := ctx) (fun _ _ => rfl)
      (by rw [execXmm_nonvec hnvC hn16C, hc1']; rfl)
    intro u hu; exact (hfr u hu).1
  -- Run `i` directly on `ρ`
  obtain ⟨ρi, hi2, hidef, hifr⟩ := inst_exec_agree_frame (ρ₂ := ρ)
    (fun u hu => hfrC u (hU u hu)) hi1
  -- `i` is non-vec so xm2 = xmms
  have hnvI : ∀ v, i ≠ .vec v := fun v e => by subst e; simp [isSimpleInst] at hsimp
  have hn16I : ∀ vop d s1 s2, i ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isSimpleInst] at hsimp
  have hnkI : ∀ k a r, i ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isSimpleInst] at hsimp
  have hxm : xm2 = xmms := by
    rw [execXmm_nonvec hnvI hn16I hnkI, Option.map_eq_some_iff] at hi1
    obtain ⟨⟨_, _⟩, _, he⟩ := hi1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  cases hxm
  -- Run `c1` on `(ρi, m2)`: ρi agrees with ρ on c1.uses because i.defs disjoint from c1.uses
  have hc1_m2 : Inst.execXmm ρ xmms m2 ctx (.chain parts) = some (ρ1, xmms, m2) := by
    rw [execXmm_nonvec hnvC hn16C, hcmem m2]; rfl
  obtain ⟨ρ'', hc2, hcdef, hcfr⟩ := inst_exec_agree_frame (ρ₂ := ρi)
    (fun u hu => ((hifr u (fun hm => hD u hm (List.mem_append_left _ hu))).2).symm) hc1_m2
  refine ⟨ρ'', ?_, fun u _ => ?_⟩
  · simp [execXmmSeq, bind, hi2, hc2]
  · by_cases hcd : u ∈ (Inst.chain parts).defs
    · have hni : u ∉ i.defs := fun hm => hD u hm (List.mem_append_right _ hcd)
      have h1u : ρ2[u]? = ρ1[u]? := (hifr u hni).1
      rcases hcdef u with he | ⟨hca, hcb⟩
      · rw [h1u, he]
      · rw [h1u, hca, hcb]; exact (hifr u hni).2.symm
    · have h2u : ρ''[u]? = ρi[u]? := (hcfr u hcd).2
      rw [h2u]
      rcases hidef u with he | ⟨hia, hib⟩
      · exact he
      · rw [hia, hib, hfrC u hcd]

private theorem commute_chain_hoist {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) :
    ∀ {hoist : List (Inst VReg)} {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
      (∀ i ∈ hoist, canHoistBefore (Inst.uses (.chain parts)) (Inst.defs (.chain parts)) i = true) →
      execXmmSeq ρ xmms mem ctx (.chain parts :: hoist) = some (ρ', xmms', mem') →
      ∃ ρ'', execXmmSeq ρ xmms mem ctx (hoist ++ [.chain parts]) = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ''
  | [], ρ, ρ', xmms, xmms', mem, mem', ctx, _, h => ⟨ρ', h, EnvEq.refl [] _⟩
  | i :: rest, ρ, ρ', xmms, xmms', mem, mem', ctx, hcan, h => by
      have hsplit : (.chain parts :: i :: rest : List (Inst VReg)) = [.chain parts, i] ++ rest := rfl
      rw [hsplit] at h
      obtain ⟨ρ1, xm1, m1, h12, hrest⟩ := execXmmSeq_append_inv h
      obtain ⟨ρ1', h12', heq1⟩ := commute_chain_one hok (hcan i (.head _)) h12
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h12'
      obtain ⟨⟨ρi, xmi, mi⟩, hi, ⟨ρc, xmc, mc⟩, hc, rfl, rfl, rfl⟩ := h12'
      obtain ⟨ρ2, hrest', heq2⟩ := execXmmSeq_envEq heq1 (fun _ _ _ _ => by simp) hrest
      have htail : execXmmSeq ρi xmi mi ctx (.chain parts :: rest) = some (ρ2, xmms', mem') := by
        simp [execXmmSeq, bind, hc, hrest']
      obtain ⟨ρ'', hrec, heq3⟩ := commute_chain_hoist hok (fun j hj => hcan j (.tail _ hj)) htail
      exact ⟨ρ'', by simp [List.cons_append, execXmmSeq, bind, hi, hrec], heq2.trans heq3⟩

/-- A pure store (`defs = []`) commutes right past `[.zero z, .chain parts2]`. -/
private theorem commute_store_zero_chain {z : VReg} {parts2 : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts2 = true) {s : Inst VReg}
    (hs : isPureStore s = true) (hdisj : regsDisjoint s.uses (z :: parts2.flatMap (·.2.1)) = true)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx [s, .zero z, .chain parts2] = some (ρ', xmms', mem')) :
    ∃ ρ'', execXmmSeq ρ xmms mem ctx [.zero z, .chain parts2, s] = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ'' := by
  have hU := regsDisjoint_mem hdisj
  have hsDefs : s.defs = [] := by cases s with | op o ds as => cases ds <;> simp [isPureStore, Inst.defs] at hs ⊢ | _ => simp [isPureStore] at hs
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hs1, ⟨ρ2, xm2, m2⟩, hz1, ⟨ρ3, xm3, m3⟩, hc2, rfl, rfl, rfl⟩ := h
  -- s has defs = [], so ρ1 agrees with ρ everywhere, and xm1 = xmms
  have hρ1 : ∀ (u : VReg), ρ1[u]? = ρ[u]? := by
    have ⟨_, _, _, hfr⟩ := inst_exec_agree_frame (ρ₂ := ρ) (fun _ _ => rfl) hs1
    intro u; exact (hfr u (by simp [hsDefs])).1
  have hnvS : ∀ v, s ≠ .vec v := fun v e => by subst e; simp [isPureStore] at hs
  have hn16S : ∀ vop d s1 s2, s ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by subst e; simp [isPureStore] at hs
  have hnkS : ∀ k a r, s ≠ .externCall k a r := fun _ _ _ e => by subst e; simp [isPureStore] at hs
  have hxm1 : xm1 = xmms := by
    rw [execXmm_nonvec hnvS hn16S hnkS, Option.map_eq_some_iff] at hs1
    obtain ⟨⟨_, _⟩, _, he⟩ := hs1; simp only [Prod.mk.injEq] at he; exact he.2.1.symm
  cases hxm1
  -- zero z does not depend on memory
  have hz_mem : ∀ (ρ0 : Env) (m0 : Memory),
      Inst.execXmm ρ0 xmms m0 ctx (.zero z) = some (ρ0.insert z 0, xmms, m0) := fun ρ0 m0 => by
    have := exec_zero ρ0 m0 ctx z
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), this]; rfl
  rw [hz_mem] at hz1
  simp only [Option.some.injEq, Prod.mk.injEq] at hz1
  obtain ⟨h21, h22, h23⟩ := hz1
  cases h21.symm; cases h22.symm; cases h23.symm
  -- chain parts2 is memory-independent
  have hnvC : ∀ v, (Inst.chain parts2 : Inst VReg) ≠ .vec v := fun _ e => by cases e
  have hn16C : ∀ vop d s1 s2, (Inst.chain parts2 : Inst VReg) ≠ .vec16 vop d s1 s2 := fun _ _ _ _ e => by cases e
  rw [execXmm_nonvec hnvC hn16C, Option.map_eq_some_iff] at hc2
  obtain ⟨⟨ρ3', m3'⟩, hc2', heq3⟩ := hc2
  simp only [Prod.mk.injEq] at heq3
  obtain ⟨h31, h32, h33⟩ := heq3
  cases h31.symm; cases h32.symm; cases h33.symm
  obtain ⟨hmem3, hcmem⟩ := chain_exec_mem_indep hok hc2'
  cases hmem3
  -- Run zero z on (ρ, mem), then chain parts2 on (ρ.insert z 0, mem)
  have hρz : EnvEq [] (ρ1.insert z 0) (ρ.insert z 0) := fun u _ => by
    by_cases hzu : z = u
    · subst hzu; simp
    · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne hzu, hρ1 u]
  have hc2_mem : Inst.execXmm (ρ1.insert z 0) xmms mem ctx (.chain parts2) = some (ρ3, xmms, mem) := by
    rw [execXmm_nonvec hnvC hn16C, hcmem mem]; rfl
  obtain ⟨ρc, hc2_run, hcdef, hcfr⟩ := inst_exec_agree_frame (ρ₂ := ρ.insert z 0) (fun u _ => hρz u (by simp)) hc2_mem
  -- Run store s on (ρc, mem): ρc agrees with ρ on s.uses since s.uses disjoint from z :: parts2.defs
  have hagreeS : ∀ u ∈ s.uses, ρ[u]? = ρc[u]? := fun u hu => by
    have hnot := hU u hu
    simp only [List.mem_cons, not_or] at hnot
    have h1 := (hcfr u hnot.2).2
    rw [h1, Std.HashMap.getElem?_insert]; simp [beq_false_of_ne (Ne.symm hnot.1)]
  obtain ⟨ρs, hs2, _, hsfr⟩ := inst_exec_agree_frame (ρ₂ := ρc) hagreeS hs1
  refine ⟨ρs, ?_, fun u _ => ?_⟩
  · simp [execXmmSeq, bind, hz_mem, hc2_run, hs2]
  · rw [(hsfr u (by simp [hsDefs])).2]
    rcases hcdef u with he | ⟨hca, hcb⟩
    · exact he
    · rw [hca, hcb]; exact hρz u (by simp)

private theorem commute_sink_zero_chain {z : VReg} {parts2 : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts2 = true) :
    ∀ {sink : List (Inst VReg)} {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word},
      (∀ s ∈ sink, isPureStore s = true) →
      regsDisjoint (sink.flatMap Inst.uses) (z :: parts2.flatMap (·.2.1)) = true →
      execXmmSeq ρ xmms mem ctx (sink ++ [.zero z, .chain parts2]) = some (ρ', xmms', mem') →
      ∃ ρ'', execXmmSeq ρ xmms mem ctx (.zero z :: .chain parts2 :: sink) = some (ρ'', xmms', mem') ∧ EnvEq [] ρ' ρ''
  | [], _, ρ', _, _, _, _, _, _, _, h => ⟨ρ', h, EnvEq.refl [] _⟩
  | s :: rest, ρ, ρ', xmms, xmms', mem, mem', ctx, hst, hdisj, h => by
      simp only [List.cons_append, execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, hs1, hrest⟩ := h
      have hdisjS : regsDisjoint s.uses (z :: parts2.flatMap (·.2.1)) = true := by
        simp only [regsDisjoint, List.all_eq_true, List.flatMap_cons, List.mem_append] at hdisj ⊢
        exact fun x hx => hdisj x (.inl hx)
      have hdisjR : regsDisjoint (rest.flatMap Inst.uses) (z :: parts2.flatMap (·.2.1)) = true := by
        simp only [regsDisjoint, List.all_eq_true, List.flatMap_cons, List.mem_append] at hdisj ⊢
        exact fun x hx => hdisj x (.inr hx)
      obtain ⟨ρ2, hrec, heq2⟩ := commute_sink_zero_chain hok (fun x hx => hst x (.tail _ hx)) hdisjR hrest
      have h2split : (.zero z :: .chain parts2 :: rest : List (Inst VReg)) = [.zero z, .chain parts2] ++ rest := rfl
      rw [h2split] at hrec
      obtain ⟨ρm, xmm, mm, hzc, hrest2⟩ := execXmmSeq_append_inv hrec
      have hszc : execXmmSeq ρ xmms mem ctx [s, .zero z, .chain parts2] = some (ρm, xmm, mm) := by
        simp only [execXmmSeq, bind, hs1, Option.bind_some]; exact hzc
      obtain ⟨ρm', hzc_s, heqm⟩ := commute_store_zero_chain hok (hst s (.head _)) hdisjS hszc
      have hzcs_split : ([.zero z, .chain parts2, s] : List (Inst VReg)) = [.zero z, .chain parts2] ++ [s] := rfl
      rw [hzcs_split] at hzc_s
      obtain ⟨ρzc, xmzc, mzc, hzc', hs'⟩ := execXmmSeq_append_inv hzc_s
      obtain ⟨ρ'', hrest3, heq3⟩ := execXmmSeq_envEq heqm (fun _ _ _ _ => by simp) hrest2
      refine ⟨ρ'', ?_, heq2.trans heq3⟩
      rw [show (.zero z :: .chain parts2 :: s :: rest : List (Inst VReg)) =
            [.zero z, .chain parts2] ++ (s :: rest) from rfl]
      rw [execXmmSeq_append hzc']
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨⟨ρs1, xms1, ms1⟩, hs1', rfl, rfl, rfl⟩ := hs'
      simp [execXmmSeq, bind, hs1', hrest3]

/-! ## 4. Core algebraic carry-chain splice (`splice_carry_chain`) -/

private theorem cmp_zero_bool_cf (cf : Bool) :
    (X86.ByteEval.aluFlags .sub .w64 0 (if cf then 1 else 0)).carry = some cf := by
  cases cf <;> decide

private theorem execRow_carryCont_flags {o : X86.Op} (ho : isCarryContOp o = true)
    {args : List X86.Arg} {core : X86.Core} {fl₁ fl₂ : X86.ByteEval.Flags}
    (hcf : fl₁.carry = fl₂.carry) :
    execRow o args core fl₁ = execRow o args core fl₂ := by
  simp only [isCarryContOp, Bool.or_eq_true, beq_iff_eq] at ho
  unfold execRow X86.Op.exec X86.Op.run
  have hflags : (X86.desc o).flagsIn = [.cf] ∧ (X86.desc o).flagsOut = X86.Table.allSet ∧ (X86.desc o).vecSem = none := by
    rcases ho with h | h <;> cases hform : o.form <;>
      simp [X86.desc, h, hform, X86.Table.adcDesc, X86.Table.sbbDesc, X86.Table.carryArithDesc]
  obtain ⟨hfi, hfo, hvec⟩ := hflags
  have hres : fl₁.restrict [.cf] = fl₂.restrict [.cf] := by
    simp [X86.ByteEval.Flags.restrict, hcf]
  have hmerge : ∀ f : X86.ByteEval.Flags,
      X86.ByteEval.Flags.merge X86.Table.allSet fl₁ f = X86.ByteEval.Flags.merge X86.Table.allSet fl₂ f := fun f => by
    simp [X86.ByteEval.Flags.merge, X86.Table.allSet, X86.FlagEffect.pick]
  simp only [hvec, hfi, hfo, hres, hmerge]

/-- Bijection map sending each element of `xs` to the corresponding element of `ys`. -/
private def pairMap : List GPR → List GPR → GPR → GPR
  | x :: xs, y :: ys => fun r => if r == x then y else pairMap xs ys r
  | _, _ => id

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
      simp only [List.nodup_cons] at hnd
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) hnd.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
      simp only [List.nodup_cons] at hnd
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) hnd.1
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
      simp only [List.nodup_cons] at hnd
      exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (by simpa using hi) (by simpa using hj) (by simpa using heq))

private theorem pairMap_mem :
    ∀ {xs ys : List GPR} {i : Nat} (hlen : xs.length = ys.length), xs.Nodup → (hi : i < xs.length) →
      pairMap xs ys (xs[i]'hi) = ys[i]'(by omega)
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, 0, _, _, _ => by simp [pairMap]
  | x :: xs, y :: ys, i + 1, hlen, hnd, hi => by
      simp only [List.nodup_cons] at hnd
      have hi' : i < xs.length := by simpa using hi
      have hne : xs[i]'hi' ≠ x := fun e => hnd.1 (e ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, pairMap, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact pairMap_mem (by simpa using hlen) hnd.2 hi'

private theorem pairMap_nodup_on {xs ys : List GPR} (hlen : xs.length = ys.length)
    (hndX : xs.Nodup) (hndY : ys.Nodup) :
    ∀ {zs : List GPR}, zs.Nodup → (∀ r ∈ zs, r ∈ xs) → (zs.map (pairMap xs ys)).Nodup := by
  intro zs hndZ hsub
  refine nodup_map_on (fun a ha b hb heq => ?_) hndZ
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem (hsub a ha)
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem (hsub b hb)
  rw [pairMap_mem hlen hndX hia, pairMap_mem hlen hndX hib] at heq
  have hi : ia = ib := nodup_getElem_inj hndY (by omega) (by omega) heq
  subst hi; rfl

private theorem bound_taken_length_eq {b₁ b₂ : Bound (VReg × GPR)}
    (heq : b₁.map Prod.fst = b₂.map Prod.fst) : b₁.taken.length = b₂.taken.length := by
  cases b₁ <;> cases b₂ <;> simp [Bound.map, Bound.taken] at heq ⊢
  · rename_i a1 _ a2
    cases a1 <;> cases a2 <;> simp [XArg.map, XArg.regs] at heq ⊢
    rename_i m1 m2
    rcases m1 with ⟨b1, i1, d1⟩; rcases m2 with ⟨b2, i2, d2⟩
    rcases b1 with _ | (_ | _) <;> rcases b2 with _ | (_ | _) <;>
      rcases i1 with _ | ⟨_, _⟩ <;> rcases i2 with _ | ⟨_, _⟩ <;>
      simp [Amode.map, Base.map, Amode.regs] at heq ⊢
  · rename_i m1 _ m2
    rcases m1 with ⟨b1, i1, d1⟩; rcases m2 with ⟨b2, i2, d2⟩
    rcases b1 with _ | (_ | _) <;> rcases b2 with _ | (_ | _) <;>
      rcases i1 with _ | ⟨_, _⟩ <;> rcases i2 with _ | ⟨_, _⟩ <;>
      simp [Amode.map, Base.map, Amode.regs] at heq ⊢

private theorem amode_map_g_eq_snd {g : GPR → GPR} {m₁ m₂ : Amode (VReg × GPR)}
    (heq : m₁.map Prod.fst = m₂.map Prod.fst) (hmap : (m₁.regs.map Prod.snd).map g = m₂.regs.map Prod.snd) :
    m₁.map (fun q => g q.2) = m₂.map Prod.snd := by
  rcases m₁ with ⟨b1, i1, d1⟩; rcases m₂ with ⟨b2, i2, d2⟩
  simp only [Amode.map, Amode.mk.injEq] at heq ⊢
  obtain ⟨hb, hi, rfl⟩ := heq
  refine ⟨?_, ?_, rfl⟩
  · cases b1 with
    | none => cases b2 <;> simp at hb ⊢
    | some x1 =>
      cases b2 with
      | none => simp at hb
      | some x2 =>
        cases x1 with
        | ctx => cases x2 <;> simp [Base.map] at hb ⊢
        | r p1 =>
          cases x2 with
          | ctx => simp [Base.map] at hb
          | r p2 =>
            simp only [Amode.regs, List.map_append, List.map_cons, List.cons_append, List.cons.injEq] at hmap
            simp [Base.map, hmap.1]
  · cases i1 with
    | none => cases i2 <;> simp at hi ⊢
    | some y1 =>
      cases i2 with
      | none => simp at hi
      | some y2 =>
        obtain ⟨q1, sc1⟩ := y1; obtain ⟨q2, sc2⟩ := y2
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi ⊢
        obtain ⟨_, rfl⟩ := hi
        have hidx : g q1.2 = q2.2 := by
          cases b1 with
          | none =>
            cases b2 with
            | none => simpa [Amode.regs] using hmap
            | some _ => simp at hb
          | some x1 =>
            cases b2 with
            | none => simp at hb
            | some x2 =>
              cases x1 with
              | ctx =>
                cases x2 with
                | ctx => simpa [Amode.regs] using hmap
                | r _ => simp [Base.map] at hb
              | r p1 =>
                cases x2 with
                | ctx => simp [Base.map] at hb
                | r p2 =>
                  have hmap' : g p1.2 = p2.2 ∧ g q1.2 = q2.2 := by simpa [Amode.regs] using hmap
                  exact hmap'.2
        exact ⟨hidx, rfl⟩

private theorem bound_map_g_eq_snd {g : GPR → GPR} {b₁ b₂ : Bound (VReg × GPR)}
    (heq : b₁.map Prod.fst = b₂.map Prod.fst) (ha₁ : b₁.Assigned) (ha₂ : b₂.Assigned)
    (hnf : b₁.fixed? = none) (hmap : b₁.taken.map g = b₂.taken) :
    b₁.map (fun q => g q.2) = b₂.map Prod.snd := by
  cases b₁ with
  | input s1 a1 =>
    cases b₂ with
    | input s2 a2 =>
      simp only [Bound.map, Bound.input.injEq] at heq ⊢
      obtain ⟨rfl, ha⟩ := heq
      refine ⟨rfl, ?_⟩
      cases a1 with
      | r p1 =>
        cases a2 with
        | r p2 => simp only [Bound.taken, XArg.regs, List.map_cons, List.cons.injEq] at hmap; simp [XArg.map, hmap.1]
        | _ => simp [XArg.map] at ha
      | m m1 =>
        cases a2 with
        | m m2 =>
          simp only [XArg.map, XArg.m.injEq] at ha ⊢
          exact amode_map_g_eq_snd ha (by simpa [Bound.taken, XArg.regs] using hmap)
        | _ => simp [XArg.map] at ha
      | i w1 =>
        cases a2 with
        | i w2 => simpa [XArg.map] using ha
        | _ => simp [XArg.map] at ha
    | _ => simp [Bound.map] at heq
  | output s1 x1 =>
    cases b₂ with
    | output s2 x2 =>
      simp only [Bound.map, Bound.output.injEq] at heq ⊢
      simp only [Bound.taken, List.map_cons, List.cons.injEq] at hmap
      exact ⟨heq.1, hmap.1⟩
    | _ => simp [Bound.map] at heq
  | tied s1 a1 x1 =>
    cases b₂ with
    | tied s2 a2 x2 =>
      simp only [Bound.map, Bound.tied.injEq] at heq ⊢
      simp only [Bound.Assigned] at ha₁ ha₂
      simp only [Bound.taken, List.map_cons, List.cons.injEq] at hmap
      exact ⟨heq.1, hmap.1, by rw [← ha₁, ← ha₂, hmap.1]⟩
    | _ => simp [Bound.map] at heq
  | memory s1 m1 =>
    cases b₂ with
    | memory s2 m2 =>
      simp only [Bound.map, Bound.memory.injEq] at heq ⊢
      exact ⟨heq.1, amode_map_g_eq_snd heq.2 (by simpa [Bound.taken] using hmap)⟩
    | _ => simp [Bound.map] at heq
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ => simp [Bound.fixed?] at hnf

private theorem bound_map_snd_eq_reassign {g : GPR → GPR} {b₁ b₂ : Bound (VReg × GPR)}
    (heq : b₁.map Prod.fst = b₂.map Prod.fst) (ha₁ : b₁.Assigned) (ha₂ : b₂.Assigned)
    (hnf : b₁.fixed? = none) (hmap : b₁.taken.map g = b₂.taken) :
    b₂.map Prod.snd = (Bound.reassign g (b₁.map fun q => (q.2, q.2))).map Prod.snd := by
  rw [Bound.reassign_snd, Bound.map_map]
  exact (bound_map_g_eq_snd heq ha₁ ha₂ hnf hmap).symm

private theorem list_map_eq_of_flatMap_pairMap {xs ys : List GPR}
    (hlen : xs.length = ys.length) (hndX : xs.Nodup) :
    ∀ {bs₁ bs₂ : List (Bound (VReg × GPR))} (pre₁ suf₁ pre₂ suf₂ : List GPR)
      (hmap : bs₁.map (Bound.map Prod.fst) = bs₂.map (Bound.map Prod.fst)),
      xs = pre₁ ++ bs₁.flatMap Bound.taken ++ suf₁ →
      ys = pre₂ ++ bs₂.flatMap Bound.taken ++ suf₂ →
      pre₁.length = pre₂.length →
      ∀ k (hk : k < bs₁.length),
        bs₁[k].taken.map (pairMap xs ys) =
          (bs₂[k]'(by have h := congrArg List.length hmap; simp at h; omega)).taken
  | [], [], _, _, _, _, _, _, _, _, _, hk => by simp at hk
  | [], _ :: _, _, _, _, _, hmap, _, _, _, _, _ => by simp at hmap
  | _ :: _, [], _, _, _, _, hmap, _, _, _, _, _ => by simp at hmap
  | b₁ :: r₁, b₂ :: r₂, pre₁, suf₁, pre₂, suf₂, hmap, hxs, hys, hpre, k, hk => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hlen1 := bound_taken_length_eq hmap.1
      cases k with
      | zero =>
        apply List.ext_getElem (by simp [hlen1])
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_cons_zero]
        have hj1' : j < b₁.taken.length := by simpa using hj1
        have hj2' : j < b₂.taken.length := by simpa using hj2
        have hltX : pre₁.length + j < xs.length := by rw [hxs]; simp; omega
        have hxget : xs[pre₁.length + j]'hltX = b₁.taken[j]'hj1' := by
          simp [hxs, List.flatMap_cons, hj1']
        have hyget : ys[pre₁.length + j]'(by omega) = b₂.taken[j]'hj2' := by
          simp [hys, hpre, List.flatMap_cons, hj2']
        rw [← hxget, pairMap_mem hlen hndX hltX, hyget]
      | succ k' =>
        exact list_map_eq_of_flatMap_pairMap hlen hndX (pre₁ ++ b₁.taken) suf₁ (pre₂ ++ b₂.taken) suf₂
          hmap.2 (by rw [hxs]; simp [List.flatMap_cons, List.append_assoc])
          (by rw [hys]; simp [List.flatMap_cons, List.append_assoc]) (by simp [hpre, hlen1]) k' (by simpa using hk)

private theorem bound_uses_eq_pair {b₁ b₂ : Bound (VReg × GPR)} {g : GPR → GPR}
    (heq : b₁.map Prod.fst = b₂.map Prod.fst) (ha₁ : b₁.Assigned) (ha₂ : b₂.Assigned)
    (hnf : b₁.fixed? = none) (hmap : b₁.taken.map g = b₂.taken) :
    ∀ k (hk : k < b₁.uses.length),
      (b₁.uses[k]'hk).1 = (b₂.uses[k]'(by
        have h := congrArg Bound.uses heq; simp [Bound.uses_map] at h
        have := congrArg List.length h; simp at this; omega)).1 ∧
      g (b₁.uses[k]'hk).2 = (b₂.uses[k]'(by
        have h := congrArg Bound.uses heq; simp [Bound.uses_map] at h
        have := congrArg List.length h; simp at this; omega)).2 := by
  intro k hk
  have h1 := congrArg Bound.uses heq
  have h2 := congrArg Bound.uses (bound_map_g_eq_snd heq ha₁ ha₂ hnf hmap)
  simp only [Bound.uses_map] at h1 h2
  have hk2 : k < b₂.uses.length := by have := congrArg List.length h1; simp at this; omega
  have he1 := congrArg (fun l => l[k]?) h1
  have he2 := congrArg (fun l => l[k]?) h2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2,
    Option.map_some, Option.some.injEq] at he1 he2
  exact ⟨he1, he2⟩

private theorem bound_defs_eq_pair {b₁ b₂ : Bound (VReg × GPR)} {g : GPR → GPR}
    (heq : b₁.map Prod.fst = b₂.map Prod.fst) (ha₁ : b₁.Assigned) (ha₂ : b₂.Assigned)
    (hnf : b₁.fixed? = none) (hmap : b₁.taken.map g = b₂.taken) :
    ∀ k (hk : k < b₁.defs.length),
      (b₁.defs[k]'hk).1 = (b₂.defs[k]'(by
        have h := congrArg Bound.defs heq; simp [Bound.defs_map] at h
        have := congrArg List.length h; simp at this; omega)).1 ∧
      g (b₁.defs[k]'hk).2 = (b₂.defs[k]'(by
        have h := congrArg Bound.defs heq; simp [Bound.defs_map] at h
        have := congrArg List.length h; simp at this; omega)).2 := by
  intro k hk
  have h1 := congrArg Bound.defs heq
  have h2 := congrArg Bound.defs (bound_map_g_eq_snd heq ha₁ ha₂ hnf hmap)
  simp only [Bound.defs_map] at h1 h2
  have hk2 : k < b₂.defs.length := by have := congrArg List.length h1; simp at this; omega
  have he1 := congrArg (fun l => l[k]?) h1
  have he2 := congrArg (fun l => l[k]?) h2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2,
    Option.map_some, Option.some.injEq] at he1 he2
  exact ⟨he1, he2⟩

private theorem boundNeed_eq (b : Bound VReg) : boundNeed b = b.need := by
  cases b with
  | input s a => cases a <;> rfl
  | _ => rfl

private theorem partShape_of_map_gpr {ap : APart VReg} {o : X86.Op} (ho : ap.1 = o)
    {defs : List VReg} {args : List (XArg VReg)}
    (h : bindRow o defs args = some (ap.2.map (Bound.map Prod.fst))) :
    PartShape (ap.1, ap.2.map (Bound.map fun q => (q.2, q.2))) := by
  obtain ⟨bs₁, bs₂, he, hs, hi, hr⟩ := bindRow_shape h
  obtain ⟨cs₁, cs₂, hcs, rfl, rfl⟩ := List.map_eq_append_iff.1 he
  subst ho
  refine ⟨⟨cs₁.map (Bound.map fun q => (q.2, q.2)), cs₂.map (Bound.map fun q => (q.2, q.2)),
    by simp [hcs], ?_, ?_⟩, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hs
  · simpa [List.map_map, Function.comp_def] using hi
  · intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    have := hr (b'.map Prod.fst) (List.mem_map_of_mem hb')
    cases b' <;> simp [Bound.RoleOk, Bound.map] at this ⊢ <;> exact this

private theorem bound_def_in_taken {b : Bound (VReg × GPR)} (ha : b.Assigned) (hnf : b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ b.defs) : q.2 ∈ b.taken := by
  cases b with
  | input _ _ | memory _ _ => simp [Bound.defs] at hq
  | output _ x => simp [Bound.defs] at hq; subst hq; simp [Bound.taken]
  | tied _ a x => simp [Bound.defs] at hq; subst hq; simp [Bound.Assigned] at ha; simp [Bound.taken, ha]
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ => simp [Bound.fixed?] at hnf

private theorem bound_use_in_taken {b : Bound (VReg × GPR)} (hnf : b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ b.uses) : q.2 ∈ b.taken := by
  cases b with
  | input _ a =>
    cases a with
    | r p => simp [Bound.uses, XArg.regs] at hq; subst hq; simp [Bound.taken, XArg.regs]
    | m m => simp only [Bound.uses, XArg.regs] at hq; simp only [Bound.taken, XArg.regs]; exact List.mem_map.2 ⟨q, hq, rfl⟩
    | i _ => simp [Bound.uses, XArg.regs] at hq
  | output _ _ => simp [Bound.uses] at hq
  | tied _ a _ => simp [Bound.uses] at hq; subst hq; simp [Bound.taken]
  | memory _ m => simp only [Bound.uses] at hq; simp only [Bound.taken]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ => simp [Bound.fixed?] at hnf

private theorem apsG_args_eq : ∀ (l : List (APart VReg)),
    (l.map fun ap => (ap.1, ap.2.map (Bound.map fun q => (q.2, q.2)))).mapM APart.args = l.mapM APart.args
  | [] => rfl
  | ap :: rest => by
      simp only [List.map_cons, List.mapM_cons, APart.args, List.map_map, Function.comp_def, Bound.map_map]
      rw [apsG_args_eq rest]

private theorem mapM_args_eq_of_snd : ∀ {l₁ : List (APart GPR)} {l₂ : List (APart VReg)},
    l₁.map (fun ap => (ap.1, ap.2.map (Bound.map Prod.snd))) =
    l₂.map (fun ap => (ap.1, ap.2.map (Bound.map Prod.snd))) →
    l₁.mapM APart.args = l₂.mapM APart.args
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      simp only [List.mapM_cons, APart.args, h.1.1, h.1.2, mapM_args_eq_of_snd h.2]

private theorem flatMap_taken_length_eq : ∀ {l1 l2 : List (Bound (VReg × GPR))},
    l1.map (Bound.map Prod.fst) = l2.map (Bound.map Prod.fst) →
    (l1.flatMap Bound.taken).length = (l2.flatMap Bound.taken).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp [List.flatMap_cons, bound_taken_length_eq h.1, flatMap_taken_length_eq h.2]

private theorem flatMap_map_fst : ∀ (l : List (APart VReg)),
    (l.flatMap (·.2)).map (Bound.map Prod.fst) =
    (l.map fun q => (q.1, q.2.map (Bound.map Prod.fst))).flatMap (·.2)
  | [] => rfl
  | ap :: rest => by
      simp only [List.flatMap_cons, List.map_cons, List.map_append]
      rw [flatMap_map_fst rest]

private theorem flatMap_getElem_of_part (l : List (APart VReg)) (i : Nat) (hi : i < l.length)
    (j : Nat) (hj : j < l[i].2.length) :
    ∃ hlt : ((l.take i).flatMap (·.2)).length + j < (l.flatMap (·.2)).length,
      (l.flatMap (·.2))[((l.take i).flatMap (·.2)).length + j]'hlt = l[i].2[j]'hj := by
  have hspl : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi]
  have hfl : l.flatMap (·.2) = (l.take i).flatMap (·.2) ++ l[i].2 ++ (l.drop (i + 1)).flatMap (·.2) := by
    have h1 := congrArg (fun xs : List (APart VReg) => xs.flatMap (·.2)) hspl
    simp only [List.flatMap_append, List.flatMap_cons] at h1
    rw [h1, List.append_assoc]
  refine ⟨by rw [hfl]; simp; omega, ?_⟩
  simp [hfl, hj]

private theorem defs_nodup_of_taken_nodup : ∀ {l : List (Bound (VReg × GPR))},
    (∀ b ∈ l, b.Assigned) → (∀ b ∈ l, b.fixed? = none) →
    (l.flatMap Bound.taken).Nodup → ((l.flatMap Bound.defs).map (·.2)).Nodup
  | [], _, _, _ => .nil
  | b :: bs, ha, hnf, hnd => by
      simp only [List.flatMap_cons, List.map_append, List.nodup_append] at hnd ⊢
      refine ⟨?_, defs_nodup_of_taken_nodup (fun x hx => ha x (.tail _ hx)) (fun x hx => hnf x (.tail _ hx)) hnd.2.1, ?_⟩
      · have hb := hnf b (.head _)
        cases b <;> simp [Bound.fixed?, Bound.defs] at hb ⊢
      · intro r1 hr1 r2 hr2 heq
        simp only [List.mem_map] at hr1 hr2
        obtain ⟨q1, hq1, rfl⟩ := hr1
        obtain ⟨q2, hq2, rfl⟩ := hr2
        obtain ⟨b2, hb2, hq2'⟩ := List.mem_flatMap.1 hq2
        exact hnd.2.2 q1.2 (bound_def_in_taken (ha b (.head _)) (hnf b (.head _)) hq1)
          q2.2 (List.mem_flatMap.2 ⟨b2, hb2, bound_def_in_taken (ha b2 (.tail _ hb2)) (hnf b2 (.tail _ hb2)) hq2'⟩) heq

private theorem defs_map_g_of_flatMap {g : GPR → GPR} :
    ∀ {l1 l2 : List (Bound (VReg × GPR))} (hl : l1.length = l2.length),
      (∀ k (hk : k < l1.length), (l2[k]'(hl ▸ hk)).defs.map (·.2) = ((l1[k]'hk).defs.map (·.2)).map g) →
      (l2.flatMap Bound.defs).map (·.2) = ((l1.flatMap Bound.defs).map (·.2)).map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, hstep => by
      simp only [List.flatMap_cons, List.map_append]
      have h0 := hstep 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [h0, defs_map_g_of_flatMap (by simpa using hl) (fun k hk => hstep (k + 1) (by simpa using hk))]

private theorem pairwise_taken_of_nodup : ∀ {l : List (APart VReg)},
    ((l.flatMap (·.2)).flatMap Bound.taken).Nodup →
    l.Pairwise (fun p q => ∀ r1 ∈ p.2.flatMap Bound.taken, ∀ r2 ∈ q.2.flatMap Bound.taken, r1 ≠ r2)
  | [], _ => .nil
  | a :: as, hnd => by
      simp only [List.flatMap_cons, List.flatMap_append, List.nodup_append] at hnd
      refine .cons (fun q hq r1 hr1 r2 hr2 => ?_) (pairwise_taken_of_nodup hnd.2.1)
      have hr2' : r2 ∈ (as.flatMap (·.2)).flatMap Bound.taken := by
        obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.1 hr2
        exact List.mem_flatMap.2 ⟨b, List.mem_flatMap.2 ⟨q, hq, hb⟩, hrb⟩
      exact hnd.2.2 r1 hr1 r2 hr2'

/-- Two `Placer`-assigned runs of the same fixed-free, stack-free, non-SIMD parts
correspond via `rows_corr_seq`, preserving flags, memory, definition values, and
framing all registers outside the written definitions. -/
private theorem rows_corr_placed
    {parts : List (X86.Op × List VReg × List (XArg VReg))}
    {bp : List (X86.Op × List (Bound VReg))}
    {aps₁ aps₂ : List (APart VReg)} {margs₁ margs₂ : List (X86.Op × List X86.Arg)}
    {c₁ c₂ c₁' : X86.Core} {fl fl' : X86.ByteEval.Flags}
    (hbp : bindParts parts = some bp)
    (hmeta : ∀ p ∈ parts, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ (X86.desc p.1).implicit = [])
    (hmap₁ : aps₁.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp)
    (hmap₂ : aps₂.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp)
    (ha₁ : ∀ ap ∈ aps₁, ∀ b ∈ ap.2, b.Assigned)
    (ha₂ : ∀ ap ∈ aps₂, ∀ b ∈ ap.2, b.Assigned)
    (hm₁ : aps₁.mapM APart.args = some margs₁)
    (hm₂ : aps₂.mapM APart.args = some margs₂)
    (htk₁ : ((aps₁.flatMap (·.2)).flatMap Bound.taken).Nodup)
    (htk₂ : ((aps₂.flatMap (·.2)).flatMap Bound.taken).Nodup)
    (h15₁ : ∀ r ∈ (aps₁.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15)
    (h15₂ : ∀ r ∈ (aps₂.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15)
    (hmem : c₁.memory = c₂.memory) (hctx : c₁.readReg .r15 = c₂.readReg .r15)
    (huseEq : ∀ (q₁ q₂ : VReg × GPR),
      let xs := (aps₁.flatMap (·.2)).flatMap Bound.taken
      let ys := (aps₂.flatMap (·.2)).flatMap Bound.taken
      q₁ ∈ (aps₁.flatMap (·.2)).flatMap Bound.uses →
      q₂ ∈ (aps₂.flatMap (·.2)).flatMap Bound.uses →
      q₁.1 = q₂.1 → pairMap xs ys q₁.2 = q₂.2 → c₁.readReg q₁.2 = c₂.readReg q₂.2)
    (hz₁ : ∀ b ∈ aps₁.flatMap (·.2), b.narrowOutput = true → ∀ q ∈ b.defs, c₁.readReg q.2 = 0)
    (hz₂ : ∀ b ∈ aps₂.flatMap (·.2), b.narrowOutput = true → ∀ q ∈ b.defs, c₂.readReg q.2 = 0)
    (hrun : margs₁.foldlM rowStep (c₁, fl) = some (c₁', fl')) :
    let xs := (aps₁.flatMap (·.2)).flatMap Bound.taken
    let ys := (aps₂.flatMap (·.2)).flatMap Bound.taken
    ∃ c₂', margs₂.foldlM rowStep (c₂, fl) = some (c₂', fl') ∧ c₁'.memory = c₂'.memory ∧
      (∀ q₁ ∈ (aps₁.flatMap (·.2)).flatMap Bound.defs,
        c₁'.readReg q₁.2 = c₂'.readReg (pairMap xs ys q₁.2)) ∧
      (∀ r, r ∉ ((aps₁.flatMap (·.2)).flatMap Bound.defs).map (·.2) → c₁'.readReg r = c₁.readReg r) ∧
      (∀ r, r ∉ ((aps₂.flatMap (·.2)).flatMap Bound.defs).map (·.2) → c₂'.readReg r = c₂.readReg r) := by
  intro xs ys
  have hlenAps : aps₁.length = aps₂.length := by
    have h1 := congrArg List.length hmap₁; have h2 := congrArg List.length hmap₂
    simp only [List.length_map] at h1 h2; omega
  have hflatMap : (aps₁.flatMap (·.2)).map (Bound.map Prod.fst) = (aps₂.flatMap (·.2)).map (Bound.map Prod.fst) := by
    have h1 : (aps₁.flatMap (·.2)).map (Bound.map Prod.fst) = bp.flatMap (·.2) := by
      rw [← hmap₁]; simp [List.flatMap_map, List.map_flatMap]
    have h2 : (aps₂.flatMap (·.2)).map (Bound.map Prod.fst) = bp.flatMap (·.2) := by
      rw [← hmap₂]; simp [List.flatMap_map, List.map_flatMap]
    exact h1.trans h2.symm
  have hlenB : (aps₁.flatMap (·.2)).length = (aps₂.flatMap (·.2)).length := by
    have := congrArg List.length hflatMap; simp only [List.length_map] at this; exact this
  have hlenXY : xs.length = ys.length := flatMap_taken_length_eq hflatMap
  let g : GPR → GPR := pairMap xs ys
  let apsG : List (APart GPR) := aps₁.map fun ap => (ap.1, ap.2.map (Bound.map fun q => (q.2, q.2)))
  have hbi := list_map_eq_of_flatMap_pairMap hlenXY htk₁ [] [] [] [] hflatMap (by simp [xs]) (by simp [ys]) rfl
  have hnoFix : ∀ ap ∈ aps₁, ∀ b ∈ ap.2, b.fixed? = none := by
    intro ap hap b hb
    have hmem : (ap.1, ap.2.map (Bound.map Prod.fst)) ∈ bp := hmap₁ ▸ List.mem_map_of_mem hap
    obtain ⟨_, _, _, hbpex⟩ := bindParts_uses_defs_nomem hbp
    obtain ⟨p, hp, _, hrow⟩ := hbpex _ hmem
    have himp := (hmeta p hp).2.2
    obtain ⟨bs₁, bs₂, he, hs, hi, _⟩ := bindRow_shape hrow
    rw [himp] at hi
    cases bs₂ with
    | cons _ _ => simp at hi
    | nil =>
      rw [List.append_nil] at he
      have hbm : b.map Prod.fst ∈ bs₁ := he ▸ List.mem_map_of_mem hb
      have hslot : (b.map Prod.fst).slot? ∈ (X86.desc p.1).slots.map some := hs ▸ List.mem_map_of_mem hbm
      simp only [List.mem_map] at hslot
      obtain ⟨s, -, hs'⟩ := hslot
      cases b <;> simp [Bound.map, Bound.slot?, Bound.fixed?] at hs' ⊢
  have hargsG1 : apsG.mapM APart.args = some margs₁ := by rw [apsG_args_eq, hm₁]
  have hargsG2 : (apsG.map (APart.reassign g)).mapM APart.args = some margs₂ := by
    rw [← hm₂]
    apply mapM_args_eq_of_snd
    apply List.ext_getElem (by simp [apsG, hlenAps])
    intro i hi1 hi2
    simp only [List.getElem_map, apsG, APart.reassign, List.map_map, Function.comp_def]
    have hi1' : i < aps₁.length := by simpa [apsG] using hi1
    have hi2' : i < aps₂.length := by simpa using hi2
    have h1i := congrArg (fun l => l[i]?) hmap₁
    have h2i := congrArg (fun l => l[i]?) hmap₂
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2',
      Option.map_some] at h1i h2i
    have hpi := h1i.trans h2i.symm
    simp only [Option.some.injEq, Prod.mk.injEq] at hpi
    refine Prod.ext hpi.1 ?_
    have hlenBi : aps₁[i].2.length = aps₂[i].2.length := by
      have := congrArg List.length hpi.2; simp only [List.length_map] at this; exact this
    apply List.ext_getElem (by simp [hlenBi])
    intro j hj1 hj2
    simp only [List.getElem_map]
    have hj1' : j < aps₁[i].2.length := by simpa using hj1
    have hj2' : j < aps₂[i].2.length := by simpa using hj2
    have hbj := congrArg (fun l => l[j]?) hpi.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj1', List.getElem?_eq_getElem hj2',
      Option.map_some, Option.some.injEq] at hbj
    have hpreLen : ((aps₁.take i).flatMap (·.2)).length = ((aps₂.take i).flatMap (·.2)).length := by
      have htake : (aps₁.take i).map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) =
          (aps₂.take i).map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) := by
        rw [List.map_take, List.map_take, hmap₁, hmap₂]
      have hf1 : ((aps₁.take i).flatMap (·.2)).map (Bound.map Prod.fst) =
          ((aps₂.take i).flatMap (·.2)).map (Bound.map Prod.fst) := by
        rw [flatMap_map_fst, flatMap_map_fst, htake]
      have := congrArg List.length hf1; simp only [List.length_map] at this; exact this
    obtain ⟨hlt1, hge1⟩ := flatMap_getElem_of_part aps₁ i hi1' j hj1'
    obtain ⟨hlt2, hge2⟩ := flatMap_getElem_of_part aps₂ i hi2' j hj2'
    have hbi' := hbi (((aps₁.take i).flatMap (·.2)).length + j) hlt1
    rw [hge1] at hbi'
    have hidx2 : (aps₂.flatMap (·.2))[((aps₁.take i).flatMap (·.2)).length + j]'(hlenB ▸ hlt1) = aps₂[i].2[j]'hj2' := by
      have heq : (aps₂.flatMap (·.2))[((aps₁.take i).flatMap (·.2)).length + j]'(hlenB ▸ hlt1) =
          (aps₂.flatMap (·.2))[((aps₂.take i).flatMap (·.2)).length + j]'hlt2 := by
        congr 1; omega
      exact heq.trans hge2
    rw [hidx2] at hbi'
    exact (bound_map_snd_eq_reassign hbj (ha₁ _ (List.getElem_mem _) _ (List.getElem_mem _))
      (ha₂ _ (List.getElem_mem _) _ (List.getElem_mem _))
      (hnoFix _ (List.getElem_mem _) _ (List.getElem_mem _)) hbi').symm
  have hflatG : apsG.flatMap (·.2) = (aps₁.flatMap (·.2)).map (Bound.map fun q => (q.2, q.2)) := by
    have h1 : ∀ (l : List (APart VReg)),
        (l.map fun ap => (ap.1, ap.2.map (Bound.map fun q => (q.2, q.2)))).flatMap (·.2) =
        (l.flatMap (·.2)).map (Bound.map fun q => (q.2, q.2)) := fun l => by
      induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.map_append, ih]
    exact h1 aps₁
  have hdefsG_eq : ((apsG.flatMap (·.2)).flatMap Bound.defs) =
      ((aps₁.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.2, q.2) := by
    rw [hflatG]
    have h2 : ∀ (l : List (Bound (VReg × GPR))),
        (l.map (Bound.map fun q => (q.2, q.2))).flatMap Bound.defs =
        (l.flatMap Bound.defs).map fun q => (q.2, q.2) := fun l => by
      induction l with
      | nil => rfl
      | cons b bs ih => simp [List.flatMap_cons, List.map_append, Bound.defs_map, ih]
    exact h2 (aps₁.flatMap (·.2))
  have husesG_eq : ((apsG.flatMap (·.2)).flatMap Bound.uses) =
      ((aps₁.flatMap (·.2)).flatMap Bound.uses).map fun q => (q.2, q.2) := by
    rw [hflatG]
    have h2 : ∀ (l : List (Bound (VReg × GPR))),
        (l.map (Bound.map fun q => (q.2, q.2))).flatMap Bound.uses =
        (l.flatMap Bound.uses).map fun q => (q.2, q.2) := fun l => by
      induction l with
      | nil => rfl
      | cons b bs ih => simp [List.flatMap_cons, List.map_append, Bound.uses_map, ih]
    exact h2 (aps₁.flatMap (·.2))
  have hdefsSubX : ∀ q ∈ (aps₁.flatMap (·.2)).flatMap Bound.defs, q.2 ∈ xs := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
    obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb
    exact List.mem_flatMap.2 ⟨b, hb, bound_def_in_taken (ha₁ ap hap b hba) (hnoFix ap hap b hba) hqb⟩
  have hdefsNd1 : (((aps₁.flatMap (·.2)).flatMap Bound.defs).map (·.2)).Nodup :=
    defs_nodup_of_taken_nodup
      (fun b hb => by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb; exact ha₁ ap hap b hba)
      (fun b hb => by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb; exact hnoFix ap hap b hba) htk₁
  have hdefsNdG1 : (((apsG.flatMap (·.2)).flatMap Bound.defs).map (·.2)).Nodup := by
    rw [hdefsG_eq]; simpa [List.map_map, Function.comp_def] using hdefsNd1
  have hdefsNdG2 : (((apsG.flatMap (·.2)).flatMap Bound.defs).map fun q => g q.1).Nodup := by
    rw [hdefsG_eq]
    have hmapG : ((((aps₁.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.2, q.2)).map fun q => g q.1) =
        (((aps₁.flatMap (·.2)).flatMap Bound.defs).map (·.2)).map g := by
      simp [List.map_map, Function.comp_def]
    rw [hmapG]
    exact pairMap_nodup_on hlenXY htk₁ htk₂ hdefsNd1 (fun r hr => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact hdefsSubX q hq)
  have hdefsMapG : (((aps₂.flatMap (·.2)).flatMap Bound.defs).map (·.2)) =
      (((aps₁.flatMap (·.2)).flatMap Bound.defs).map (·.2)).map g := by
    refine defs_map_g_of_flatMap hlenB fun k hk => ?_
    have hbk := congrArg (fun l => l[k]?) hflatMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlenB ▸ hk),
      Option.map_some, Option.some.injEq] at hbk
    let bs₁ := aps₁.flatMap (·.2)
    let bs₂ := aps₂.flatMap (·.2)
    have hmem1 : bs₁[k]'hk ∈ bs₁ := List.getElem_mem hk
    have hmem2 : bs₂[k]'(hlenB ▸ hk) ∈ bs₂ := List.getElem_mem (hlenB ▸ hk)
    have ha1k : (bs₁[k]'hk).Assigned := by
      obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hmem1; exact ha₁ ap hap _ hba
    have ha2k : (bs₂[k]'(hlenB ▸ hk)).Assigned := by
      obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hmem2; exact ha₂ ap hap _ hba
    have hnf1k : (bs₁[k]'hk).fixed? = none := by
      obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hmem1; exact hnoFix ap hap _ hba
    have hlenD : (bs₁[k]'hk).defs.length = (bs₂[k]'(hlenB ▸ hk)).defs.length := by
      have := congrArg (fun b => b.defs.length) hbk; simpa [Bound.defs_map] using this
    apply List.ext_getElem (by
      change ((bs₂[k]'(hlenB ▸ hk)).defs.map Prod.snd).length = (((bs₁[k]'hk).defs.map Prod.snd).map g).length
      simp [hlenD])
    intro j hj1 _
    simp only [List.getElem_map]
    exact (bound_defs_eq_pair hbk ha1k ha2k hnf1k (hbi k hk) j (by simpa [bs₁, bs₂, hlenD] using hj1)).2.symm
  have hpwTaken := pairwise_taken_of_nodup htk₁
  have hshapeG : ∀ ap ∈ apsG, PartShape ap ∧ (X86.desc ap.1).stack = .none ∧
      (X86.desc ap.1).vecSem = none ∧ ∀ i ∈ (X86.desc ap.1).implicit, i.role.reads = true ∨ IxCC.Xv.Validate.Wide i.width := by
    intro apG hapG
    simp only [apsG, List.mem_map] at hapG; obtain ⟨ap, hap, rfl⟩ := hapG
    have hmem : (ap.1, ap.2.map (Bound.map Prod.fst)) ∈ bp := hmap₁ ▸ List.mem_map_of_mem hap
    obtain ⟨_, _, _, hbpex⟩ := bindParts_uses_defs_nomem hbp
    obtain ⟨p, hp, hpo, hrow⟩ := hbpex _ hmem
    obtain ⟨hst, hvc, himp⟩ := hmeta p hp
    exact ⟨partShape_of_map_gpr hpo hrow, by rw [hpo]; exact hst, by rw [hpo]; exact hvc,
      by rw [hpo, himp]; intro _ hm; cases hm⟩
  have haG : ∀ ap ∈ apsG, ∀ b ∈ ap.2, b.Assigned ∧ (b.reassign g).Assigned := by
    intro apG hapG b hb
    simp only [apsG, List.mem_map] at hapG; obtain ⟨ap, hap, rfl⟩ := hapG
    simp only [List.mem_map] at hb; obtain ⟨b', hb', rfl⟩ := hb
    have hnf := hnoFix ap hap b' hb'; have ha' := ha₁ ap hap b' hb'
    cases b' <;> simp [Bound.fixed?, Bound.map, Bound.Assigned, Bound.reassign] at hnf ha' ⊢
    exact ⟨ha', congrArg g ha'⟩
  have hpw1 : apsG.Pairwise (fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, d.2 ≠ u.2) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpw d hd u hu => ?_) hpwTaken
    simp only [List.flatMap_map, Bound.defs_map, Bound.uses_map, List.mem_flatMap, List.mem_map] at hd hu
    obtain ⟨b1, hb1, d1, hd1, rfl⟩ := hd; obtain ⟨b2, hb2, u2, hu2, rfl⟩ := hu
    exact hpw d1.2 (List.mem_flatMap.2 ⟨b1, hb1, bound_def_in_taken (ha₁ p hp b1 hb1) (hnoFix p hp b1 hb1) hd1⟩)
      u2.2 (List.mem_flatMap.2 ⟨b2, hb2, bound_use_in_taken (hnoFix q hq b2 hb2) hu2⟩)
  have hpw2 : apsG.Pairwise (fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, g d.1 ≠ g u.1) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpw d hd u hu => ?_) hpwTaken
    simp only [List.flatMap_map, Bound.defs_map, Bound.uses_map, List.mem_flatMap, List.mem_map] at hd hu
    obtain ⟨b1, hb1, d1, hd1, rfl⟩ := hd; obtain ⟨b2, hb2, u2, hu2, rfl⟩ := hu
    have h1x : d1.2 ∈ xs := List.mem_flatMap.2 ⟨b1, List.mem_flatMap.2 ⟨p, hp, hb1⟩,
      bound_def_in_taken (ha₁ p hp b1 hb1) (hnoFix p hp b1 hb1) hd1⟩
    have h2x : u2.2 ∈ xs := List.mem_flatMap.2 ⟨b2, List.mem_flatMap.2 ⟨q, hq, hb2⟩,
      bound_use_in_taken (hnoFix q hq b2 hb2) hu2⟩
    have hne : d1.2 ≠ u2.2 := hpw d1.2 (List.mem_flatMap.2 ⟨b1, hb1, bound_def_in_taken (ha₁ p hp b1 hb1) (hnoFix p hp b1 hb1) hd1⟩)
      u2.2 (List.mem_flatMap.2 ⟨b2, hb2, bound_use_in_taken (hnoFix q hq b2 hb2) hu2⟩)
    intro heq
    obtain ⟨i1, hi1, h1e⟩ := List.getElem_of_mem h1x
    obtain ⟨i2, hi2, h2e⟩ := List.getElem_of_mem h2x
    rw [← h1e, ← h2e] at heq hne
    dsimp only [g] at heq
    rw [pairMap_mem hlenXY htk₁ hi1, pairMap_mem hlenXY htk₁ hi2] at heq
    have hi : i1 = i2 := nodup_getElem_inj htk₂ (hlenXY ▸ hi1) (hlenXY ▸ hi2) heq
    subst hi; exact hne rfl
  have h15G : ∀ d ∈ (apsG.flatMap (·.2)).flatMap Bound.defs, d.2 ≠ .r15 ∧ g d.1 ≠ .r15 := by
    intro d hd; rw [hdefsG_eq, List.mem_map] at hd; obtain ⟨q, hq, rfl⟩ := hd
    have hqx := hdefsSubX q hq
    refine ⟨h15₁ q.2 hqx, ?_⟩
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hqx
    rw [← hix]; dsimp only [g]; rw [pairMap_mem hlenXY htk₁ hi]; exact h15₂ _ (List.getElem_mem _)
  have huseG2 : ∀ q ∈ (apsG.flatMap (·.2)).flatMap Bound.uses, c₂.readReg (g q.1) = c₁.readReg q.1 := by
    intro q hq; rw [husesG_eq, List.mem_map] at hq; obtain ⟨q₁, hq₁, rfl⟩ := hq
    obtain ⟨b₁, hb₁, hqb₁⟩ := List.mem_flatMap.1 hq₁
    obtain ⟨k, hk, hbk1⟩ := List.getElem_of_mem hb₁
    let b₂ := (aps₂.flatMap (·.2))[k]'(hlenB ▸ hk)
    have hbk := congrArg (fun l => l[k]?) hflatMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlenB ▸ hk),
      Option.map_some, Option.some.injEq] at hbk
    rw [hbk1] at hbk
    have ha1k : b₁.Assigned := by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb₁; exact ha₁ ap hap b₁ hba
    have ha2k : b₂.Assigned := by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 (List.getElem_mem (hlenB ▸ hk)); exact ha₂ ap hap b₂ hba
    have hnf1k : b₁.fixed? = none := by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb₁; exact hnoFix ap hap b₁ hba
    obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hqb₁
    have hlenU : b₁.uses.length = b₂.uses.length := by
      have := congrArg (fun b => b.uses.length) hbk; simpa [Bound.uses_map] using this
    obtain ⟨hu1, hu2⟩ := bound_uses_eq_pair hbk ha1k ha2k hnf1k (hbk1 ▸ hbi k hk) j hj
    rw [hqj] at hu1 hu2
    change c₂.readReg (pairMap xs ys q₁.2) = c₁.readReg q₁.2
    rw [hu2]
    exact (huseEq q₁ (b₂.uses[j]'(hlenU ▸ hj)) hq₁
      (List.mem_flatMap.2 ⟨b₂, List.getElem_mem _, List.getElem_mem _⟩) hu1 hu2).symm
  have hzG2 : ∀ b ∈ apsG.flatMap (·.2), b.narrowOutput = true → ∀ q ∈ b.defs, c₂.readReg (g q.1) = 0 := by
    intro b hb hn q hq
    simp only [apsG, List.flatMap_map, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨ap, hap, b', hb', rfl⟩ := hb
    simp only [Bound.defs_map, List.mem_map] at hq; obtain ⟨q', hq', rfl⟩ := hq
    have hb'mem : b' ∈ aps₁.flatMap (·.2) := List.mem_flatMap.2 ⟨ap, hap, hb'⟩
    obtain ⟨k, hk, hbk1⟩ := List.getElem_of_mem hb'mem
    let b₂ := (aps₂.flatMap (·.2))[k]'(hlenB ▸ hk)
    have hbk := congrArg (fun l => l[k]?) hflatMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlenB ▸ hk),
      Option.map_some, Option.some.injEq] at hbk
    rw [hbk1] at hbk
    have ha2k : b₂.Assigned := by obtain ⟨ap2, hap2, hba2⟩ := List.mem_flatMap.1 (List.getElem_mem (hlenB ▸ hk)); exact ha₂ ap2 hap2 b₂ hba2
    obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq'
    obtain ⟨_, hd2⟩ := bound_defs_eq_pair hbk (ha₁ ap hap b' hb') ha2k (hnoFix ap hap b' hb') (hbk1 ▸ hbi k hk) j hj
    rw [hqj] at hd2
    change c₂.readReg (pairMap xs ys q'.2) = 0
    rw [hd2]
    have hn2 : b₂.narrowOutput = true := by
      have h1 : b'.narrowOutput = true := by
        cases b' <;> simp only [Bound.narrowOutput, Bound.map] at hn ⊢ <;> exact hn
      have hbk' : Bound.map Prod.fst b' = Bound.map Prod.fst b₂ := hbk
      cases b' with
      | output s1 _ =>
        cases hb₂ : b₂ with
        | output s2 _ =>
          rw [hb₂] at hbk'; simp only [Bound.map] at hbk'
          injection hbk' with hs; simp only [Bound.narrowOutput] at h1 ⊢; rw [← hs]; exact h1
        | _ => rw [hb₂] at hbk'; simp [Bound.map] at hbk'
      | _ => simp [Bound.narrowOutput] at h1
    exact hz₂ b₂ (List.getElem_mem _) hn2 _ (List.getElem_mem _)
  obtain ⟨c₂', hrun₂, hmem', hdefs', hfr₁, hfr₂⟩ := rows_corr_seq (val := fun r => c₁.readReg r) (g := g)
    (aps := apsG) hargsG1 hargsG2 hshapeG haG hpw1 hpw2 h15G hmem hctx
    (fun q hq => by rw [husesG_eq, List.mem_map] at hq; obtain ⟨q', _, rfl⟩ := hq; rfl)
    huseG2
    (fun b hb hn q hq => by
      simp only [apsG, List.flatMap_map, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨ap, hap, b', hb', rfl⟩ := hb
      simp only [Bound.defs_map, List.mem_map] at hq; obtain ⟨q', hq', rfl⟩ := hq
      have h1 : b'.narrowOutput = true := by
        cases b' <;> simp only [Bound.narrowOutput, Bound.map] at hn ⊢ <;> exact hn
      exact hz₁ b' (List.mem_flatMap.2 ⟨ap, hap, hb'⟩) h1 q' hq')
    hzG2 hdefsNdG1 hdefsNdG2 hrun
  refine ⟨c₂', hrun₂, hmem', ?_, ?_, ?_⟩
  · intro q₁ hq₁; exact hdefs' (q₁.2, q₁.2) (by rw [hdefsG_eq]; exact List.mem_map_of_mem hq₁)
  · intro r hr; exact hfr₁ r (by rw [hdefsG_eq]; simpa [List.map_map, Function.comp_def] using hr)
  · intro r hr
    exact hfr₂ r (by
      rw [hdefsG_eq, List.map_map]
      have hEq : (((aps₁.flatMap (·.2)).flatMap Bound.defs).map (fun q => g q.2)) =
          ((aps₂.flatMap (·.2)).flatMap Bound.defs).map (·.2) := by
        rw [hdefsMapG]; simp [List.map_map, Function.comp_def]
      simpa [Function.comp_def, hEq] using hr)

/-- A single `setb r` row extracts `CF` into `r` (when `r` starts at `0`), leaving
memory and all other registers unchanged. -/
private theorem setb_row_spec {r : GPR} {core core' : X86.Core} {fl fl' : X86.ByteEval.Flags}
    (hz : core.readReg r = 0)
    (h : execRow (X86.Op.setccM .unsignedLt) [.reg r] core fl = some (core', fl')) :
    ∃ cf : Bool, fl.carry = some cf ∧ core'.readReg r = (if cf then 1 else 0) ∧
      core'.memory = core.memory ∧ ∀ r', r' ≠ r → core'.readReg r' = core.readReg r' := by
  simp only [execRow, X86.Op.exec, X86.Op.run, X86.Op.inputs, X86.Op.stage, X86.readSlots, X86.readImplicits,
    X86.desc, X86.Op.setccM, X86.Table.setccDesc, X86.Table.setccSem, X86.Table.rmSlot,
    X86.Condition.reads, X86.ByteEval.Flags.restrict, X86.ByteEval.Flags.test] at h
  cases hcf : fl.carry with
  | none => simp only [hcf, bind, Except.bind, Except.mapError] at h; cases h
  | some cf =>
    simp only [hcf, bind, Except.bind, Except.mapError, pure, Except.pure, X86.writeSlots, X86.Arg.store,
      X86.writeImplicits, List.headD] at h
    injection h with h'; simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨cf, rfl, ?_, rfl, ?_⟩
    · simp only [X86.Core.writeReg, X86.Core.setReg, X86.Core.readReg, X86.Registers.set,
        beq_self_eq_true, ↓reduceIte]
      have hz' : core.registers r = 0 := hz
      rw [hz']
      cases cf <;> rfl
    · intro r' hne
      simp [X86.Core.writeReg, X86.Core.setReg, X86.Core.readReg, X86.Registers.set, beq_false_of_ne hne]

/-- A single `cmp rz, rc` row with `rz = 0` and `rc = if cf then 1 else 0` leaves
`core` unchanged and sets `CF = some cf`. -/
private theorem cmp_row_spec {rz rc : GPR} {cf : Bool} {core core' : X86.Core} {fl' : X86.ByteEval.Flags}
    (hz : core.readReg rz = 0) (hc : core.readReg rc = if cf then 1 else 0)
    (h : execRow cmpMR64 [.reg rz, .reg rc] core {} = some (core', fl')) :
    core' = core ∧ fl'.carry = some cf := by
  simp only [execRow, X86.Op.exec, X86.Op.run, X86.Op.inputs, X86.Op.stage, X86.readSlots, X86.readImplicits,
    X86.desc, X86.Table.arithDesc, X86.Table.cmpArith, X86.Table.rmSlot,
    X86.Table.regSlot, X86.Arg.load, hz, hc, bind, Except.bind, Except.mapError, pure, Except.pure,
    X86.writeSlots, X86.writeImplicits, X86.ByteEval.Flags.merge, X86.Table.allSet,
    X86.FlagEffect.pick] at h
  injection h with h'; simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  simpa [X86.ByteEval.Flags.merge, X86.Table.allSet, X86.FlagEffect.pick] using cmp_zero_bool_cf cf

private theorem splitTrailingSetb_spec :
    ∀ {parts init : List (X86.Op × List VReg × List (XArg VReg))} {c : VReg},
      splitTrailingSetb parts = some (init, c) →
      parts = init ++ [(X86.Op.setccM .unsignedLt, [c], [])]
  | [], _, _, h => by simp [splitTrailingSetb] at h
  | [(o, ds, as)], init, c, h => by
      cases ds with
      | nil => simp [splitTrailingSetb] at h
      | cons d ds' =>
        cases ds' with
        | cons _ _ => simp [splitTrailingSetb] at h
        | nil =>
          cases as with
          | cons _ _ => simp [splitTrailingSetb] at h
          | nil =>
            simp only [splitTrailingSetb] at h
            split at h
            · rename_i heq
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [beq_iff_eq] at heq; subst heq; rfl
            · cases h
  | p :: q :: rest, init, c, h => by
      simp only [splitTrailingSetb] at h
      cases hs : splitTrailingSetb (q :: rest) with
      | none => simp [hs] at h
      | some res =>
        obtain ⟨init', c'⟩ := res
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := splitTrailingSetb_spec hs
        simpa using congrArg (p :: ·) ih

private theorem distinct_nodup : ∀ {xs : List VReg}, distinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
      simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.2 ⟨fun hm => ?_, distinct_nodup h.2⟩
      rw [List.contains_iff_mem.2 hm] at h; cases h.1

private theorem bindParts_append {p1 p2 : List (X86.Op × List VReg × List (XArg VReg))} :
    bindParts (p1 ++ p2) = (do let b1 ← bindParts p1; let b2 ← bindParts p2; pure (b1 ++ b2)) := by
  simp [bindParts, List.mapM_append]

private theorem bindParts_meta_of_spliceOk {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (hok : chainSpliceOk parts = true) :
    ∃ bp, bindParts parts = some bp ∧
      (∀ p ∈ parts, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ (X86.desc p.1).implicit = []) ∧
      (bp.flatMap (·.2)).filterMap Bound.fixed? = [] ∧
      ((bp.flatMap (·.2)).map Bound.need).sum ≤ 11 ∧
      (parts.flatMap (·.2.1)).Nodup ∧
      (∀ d ∈ parts.flatMap (·.2.1), d ∉ parts.flatMap (fun p => xargsRegs p.2.2)) := by
  unfold chainSpliceOk at hok
  cases hbp : bindParts parts with
  | none => simp [hbp] at hok
  | some bp =>
    simp only [hbp, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, Bool.not_eq_true',
      decide_eq_true_eq, List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨⟨⟨_, hcr⟩, hvec⟩, hfix⟩, hneed⟩, hdist⟩, hdisj⟩ := hok
    unfold chainRowsOk at hcr
    simp only [Bool.and_eq_true, List.all_eq_true] at hcr
    refine ⟨bp, rfl, ?_, hfix, ?_, distinct_nodup hdist, ?_⟩
    · intro p hp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
      have hzi : (parts[idx], idx) ∈ parts.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simp [hidx]
      have hr := hcr.2 _ hzi
      simp only [beq_iff_eq] at hr
      have hv := hvec _ hp
      simp only [Option.isNone_iff_eq_none] at hv
      exact ⟨hr.1.1.2, hv.1, hv.2⟩
    · have : (bp.flatMap (·.2)).map Bound.need = (bp.flatMap (·.2)).map boundNeed := by
        congr 1; funext b; exact (boundNeed_eq b).symm
      rw [this]; exact hneed
    · intro d hd hm
      exact hdisj d hd (List.contains_iff_mem.2 hm)

private theorem mapM_mem_left {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, _, h => nomatch h
  | a :: as, ys, h, x, hx => by
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨y, hy, ys', hys', rfl⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨y, hy⟩
      · exact mapM_mem_left hys' x hx'

private theorem execBound_uses_defined {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (h : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∀ x ∈ (parts.flatMap (·.2)).flatMap Bound.uses, ∃ w, ρ[x]? = some w := by
  unfold execBound at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, p⟩, hpl, vals, hvals, _⟩ := h
  have hpl' := hpl
  rw [← parts_map_id (parts := parts)] at hpl'
  obtain ⟨aps, hmap, -, -, -, hloads, -⟩ := placeParts_spec (f := id) hpl'
  simp only [id] at hloads
  intro x hx
  have hbs : parts.flatMap (·.2) = (aps.flatMap (·.2)).map (Bound.map Prod.fst) := by
    rw [← hmap, flatMap_map_fst]
  rw [hbs] at hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨b', ⟨b, hb, rfl⟩, hxb⟩ := hx
  rw [Bound.uses_map, List.mem_map] at hxb
  obtain ⟨q, hq, rfl⟩ := hxb
  have hql : (q.2, q.1) ∈ p.loads := by
    rw [hloads]; simp only [List.mem_append, List.mem_reverse, List.mem_map]
    exact .inl ⟨q, List.mem_flatMap.2 ⟨b, List.mem_flatMap.2 hb, hq⟩, rfl⟩
  obtain ⟨v, hv⟩ := mapM_mem_left hvals _ hql
  simp only [loadValue, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hv
  obtain ⟨w, hw, _⟩ := hv; exact ⟨w, hw⟩

private theorem fixedUse_nodup_of_fixed_nil {bs : List (Bound VReg)}
    (hfx : bs.filterMap Bound.fixed? = []) : (bs.filterMap Bound.fixedUse?).Nodup := by
  have : bs.filterMap Bound.fixedUse? = [] := by
    rw [List.filterMap_eq_nil_iff] at hfx ⊢
    intro b hb; have := hfx b hb; cases b <;> simp_all [Bound.fixed?, Bound.fixedUse?]
  rw [this]; exact List.nodup_nil

private theorem noFixed_of_map_fixed_nil {aps : List (APart VReg)} {bp : List (X86.Op × List (Bound VReg))}
    (hmap : aps.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp)
    (hfx : (bp.flatMap (·.2)).filterMap Bound.fixed? = []) :
    ∀ b ∈ aps.flatMap (·.2), b.fixed? = none := by
  intro b hb
  have hbm : b.map Prod.fst ∈ bp.flatMap (·.2) := by
    rw [← hmap]; simp only [List.flatMap_map, List.mem_flatMap]
    obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb
    exact ⟨ap, hap, List.mem_map_of_mem hba⟩
  rw [List.filterMap_eq_nil_iff] at hfx
  have := hfx _ hbm; cases b <;> simp [Bound.map, Bound.fixed?] at this ⊢

private theorem use_in_taken_of_noFixed {aps : List (APart VReg)}
    (hnf : ∀ b ∈ aps.flatMap (·.2), b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ (aps.flatMap (·.2)).flatMap Bound.uses) :
    q.2 ∈ (aps.flatMap (·.2)).flatMap Bound.taken := by
  obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
  exact List.mem_flatMap.2 ⟨b, hb, bound_use_in_taken (hnf b hb) hqb⟩

private theorem def_in_taken_of_noFixed {aps : List (APart VReg)}
    (ha : ∀ ap ∈ aps, ∀ b ∈ ap.2, b.Assigned)
    (hnf : ∀ b ∈ aps.flatMap (·.2), b.fixed? = none)
    {q : VReg × GPR} (hq : q ∈ (aps.flatMap (·.2)).flatMap Bound.defs) :
    q.2 ∈ (aps.flatMap (·.2)).flatMap Bound.taken := by
  obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
  obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb
  exact List.mem_flatMap.2 ⟨b, hb, bound_def_in_taken (ha ap hap b hba) (hnf b hb) hqb⟩

private theorem bindImplicits_defs_eq :
    ∀ {is : List X86.Implicit} {ds : List VReg} {as : List (XArg VReg)} {bs : List (Bound VReg)},
      bindImplicits is ds as = some bs → bs.flatMap Bound.defs = ds
  | [], [], [], _, h => by simp [bindImplicits] at h; subst h; rfl
  | [], _ :: _, _, _, h => by simp [bindImplicits] at h
  | [], [], _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, ds, as, bs, h => by
      unfold bindImplicits at h
      cases hr : i.role.reads <;> cases hw : i.role.writes <;> simp only [hr, hw] at h
      · cases h
      · cases ds with
        | nil => simp at h
        | cons x ds =>
          cases h1 : bindImplicits is ds as with
          | none => simp [h1] at h
          | some bs1 =>
            simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
            subst h; simp [Bound.defs, bindImplicits_defs_eq h1]
      · cases as with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases h1 : bindImplicits is ds as with
            | none => simp [h1] at h
            | some bs1 =>
              simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
              subst h; simp [Bound.defs, bindImplicits_defs_eq h1]
          | _ => simp at h
      · cases as with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases ds with
            | nil => simp at h
            | cons x ds =>
              cases h1 : bindImplicits is ds as with
              | none => simp [h1] at h
              | some bs1 =>
                simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
                subst h; simp [Bound.defs, bindImplicits_defs_eq h1]
          | _ => simp at h

private theorem bindSlots_defs_eq :
    ∀ {ss : List X86.Slot} {ds ds' : List VReg} {as as' : List (XArg VReg)} {bs : List (Bound VReg)},
      bindSlots ss ds as = some (bs, ds', as') → bs.flatMap Bound.defs ++ ds' = ds
  | [], ds, ds', as, as', bs, h => by
      simp only [bindSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | s :: ss, ds, ds', as, as', bs, h => by
      unfold bindSlots at h; dsimp only at h
      cases hs : s.role with
      | read | address =>
        rw [hs] at h
        cases as with
        | nil => simp at h
        | cons a as =>
          cases h1 : bindSlots ss ds as with
          | none => simp [h1] at h
          | some r =>
            obtain ⟨bs1, d1, a1⟩ := r
            simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
      | readWrite =>
        rw [hs] at h
        cases as with
        | nil => simp at h
        | cons a as =>
          cases a with
          | r y =>
            cases ds with
            | nil => simp at h
            | cons x ds =>
              cases h1 : bindSlots ss ds as with
              | none => simp [h1] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
          | m am =>
            cases h1 : bindSlots ss ds as with
            | none => simp [h1] at h
            | some r =>
              obtain ⟨bs1, d1, a1⟩ := r
              simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
          | i _ => simp at h
      | write =>
        rw [hs] at h
        cases as with
        | nil =>
          cases ds with
          | nil => simp at h
          | cons x ds =>
            cases h1 : bindSlots ss ds [] with
            | none => simp [h1] at h
            | some r =>
              obtain ⟨bs1, d1, a1⟩ := r
              simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
        | cons a as =>
          cases a with
          | m am =>
            by_cases hm : s.kinds.contains .mem
            · simp only [hm, ↓reduceIte] at h
              cases h1 : bindSlots ss ds as with
              | none => simp [h1] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
              cases ds with
              | nil => simp at h
              | cons x ds =>
                cases h1 : bindSlots ss ds (.m am :: as) with
                | none => simp [h1] at h
                | some r =>
                  obtain ⟨bs1, d1, a1⟩ := r
                  simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
          | r y =>
            cases ds with
            | nil => simp at h
            | cons x ds =>
              cases h1 : bindSlots ss ds (.r y :: as) with
              | none => simp [h1] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]
          | i w =>
            cases ds with
            | nil => simp at h
            | cons x ds =>
              cases h1 : bindSlots ss ds (.i w :: as) with
              | none => simp [h1] at h
              | some r =>
                obtain ⟨bs1, d1, a1⟩ := r
                simp only [h1, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h; simp [Bound.defs, bindSlots_defs_eq h1]

private theorem bindParts_defs_eq :
    ∀ {ps : List (X86.Op × List VReg × List (XArg VReg))} {bps : List (X86.Op × List (Bound VReg))},
      bindParts ps = some bps → (bps.flatMap (·.2)).flatMap Bound.defs = ps.flatMap (·.2.1)
  | [], _, h => by simp [bindParts] at h; subst h; rfl
  | p :: ps, bps, h => by
      simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, ⟨bs, hbs, rfl⟩, bps', hbps', rfl⟩ := h
      simp only [List.flatMap_cons, List.flatMap_append]
      unfold bindRow at hbs
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbs
      obtain ⟨⟨bs1, d1, a1⟩, h1, bs2, h2, rfl⟩ := hbs
      rw [List.flatMap_append, bindImplicits_defs_eq h2, bindSlots_defs_eq h1, bindParts_defs_eq hbps']

private theorem flatMap_defs_map_fst : ∀ (l : List (APart VReg)),
    ((l.flatMap (·.2)).flatMap Bound.defs).map Prod.fst =
    ((l.map fun q => (q.1, q.2.map (Bound.map Prod.fst))).flatMap (·.2)).flatMap Bound.defs
  | [] => rfl
  | ap :: rest => by
      simp only [List.flatMap_cons, List.map_cons, List.flatMap_append, List.map_append]
      congr 1
      · induction ap.2 with
        | nil => rfl
        | cons b bs ih => simp [List.flatMap_cons, List.map_append, Bound.defs_map, ih]
      · exact flatMap_defs_map_fst rest

private theorem defs_list_eq_of_map {l1 l2 : List (APart VReg)} {bp0 : List (X86.Op × List (Bound VReg))}
    (hm1 : l1.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp0)
    (hm2 : l2.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp0) :
    ((l1.flatMap (·.2)).flatMap Bound.defs).map Prod.fst =
    ((l2.flatMap (·.2)).flatMap Bound.defs).map Prod.fst := by
  rw [flatMap_defs_map_fst, hm1, flatMap_defs_map_fst, hm2]

private theorem defs_pair_all {g : GPR → GPR} :
    ∀ {a b : List (Bound (VReg × GPR))}
      (hm : a.map (Bound.map Prod.fst) = b.map (Bound.map Prod.fst)),
      (∀ x ∈ a, x.Assigned) → (∀ y ∈ b, y.Assigned) → (∀ x ∈ a, x.fixed? = none) →
      (∀ i (hi : i < a.length), a[i].taken.map g =
        (b[i]'(by have h := congrArg List.length hm; simp only [List.length_map] at h; omega)).taken) →
      ∀ k (hk : k < (a.flatMap Bound.defs).length),
        let hk2 : k < (b.flatMap Bound.defs).length := by
          have h1 : (a.flatMap Bound.defs).map Prod.fst = (b.flatMap Bound.defs).map Prod.fst := by
            have h := congrArg (fun l => l.flatMap Bound.defs) hm
            simpa [List.flatMap_map, List.map_flatMap, Bound.defs_map] using h
          have h2 := congrArg List.length h1; simp only [List.length_map] at h2; omega
        ((a.flatMap Bound.defs)[k]'hk).1 = ((b.flatMap Bound.defs)[k]'hk2).1 ∧
        g ((a.flatMap Bound.defs)[k]'hk).2 = ((b.flatMap Bound.defs)[k]'hk2).2
  | [], _, _, _, _, _, _, _, hk => by simp at hk
  | _ :: _, [], hm, _, _, _, _, _, _ => by simp at hm
  | x :: xs, y :: ys, hm, ha', hb', hnf', hbi', k, hk => by
      simp only [List.map_cons, List.cons.injEq] at hm
      have hlenD0 : x.defs.length = y.defs.length := by
        have := congrArg (fun b => b.defs.length) hm.1; simpa [Bound.defs_map] using this
      by_cases hk0 : k < x.defs.length
      · have hpair := bound_defs_eq_pair hm.1 (ha' x (.head _)) (hb' y (.head _))
          (hnf' x (.head _)) (hbi' 0 (by simp)) k hk0
        have hk0y : k < y.defs.length := hlenD0 ▸ hk0
        simp only [List.flatMap_cons, List.getElem_append_left hk0, List.getElem_append_left hk0y]
        exact hpair
      · have hk' : k - x.defs.length < (xs.flatMap Bound.defs).length := by
          simp only [List.flatMap_cons, List.length_append] at hk; omega
        have ih' := defs_pair_all hm.2 (fun z hz => ha' z (.tail _ hz)) (fun z hz => hb' z (.tail _ hz))
          (fun z hz => hnf' z (.tail _ hz))
          (fun i hi => hbi' (i + 1) (by simpa using hi)) (k - x.defs.length) hk'
        have hgeX : x.defs.length ≤ k := Nat.le_of_not_lt hk0
        have hgeY : y.defs.length ≤ k := hlenD0 ▸ hgeX
        simp only [List.flatMap_cons, List.getElem_append_right hgeX, List.getElem_append_right hgeY, hlenD0]
        simpa [hlenD0] using ih'

private theorem defCorr_of_placed {l1 l2 : List (APart VReg)} {bp0 : List (X86.Op × List (Bound VReg))}
    {cA cB : X86.Core}
    (hm1 : l1.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp0)
    (hm2 : l2.map (fun q => (q.1, q.2.map (Bound.map Prod.fst))) = bp0)
    (hal1 : ∀ ap ∈ l1, ∀ b ∈ ap.2, b.Assigned)
    (hal2 : ∀ ap ∈ l2, ∀ b ∈ ap.2, b.Assigned)
    (hnf1 : ∀ b ∈ l1.flatMap (·.2), b.fixed? = none)
    (htkL1 : ((l1.flatMap (·.2)).flatMap Bound.taken).Nodup)
    (hval : ∀ q₁ ∈ (l1.flatMap (·.2)).flatMap Bound.defs,
      cA.readReg q₁.2 = cB.readReg (pairMap ((l1.flatMap (·.2)).flatMap Bound.taken) ((l2.flatMap (·.2)).flatMap Bound.taken) q₁.2))
    (k : Nat) (hk : k < ((l1.flatMap (·.2)).flatMap Bound.defs).length) :
    let d1 := ((l1.flatMap (·.2)).flatMap Bound.defs)[k]'hk
    let hk2 : k < ((l2.flatMap (·.2)).flatMap Bound.defs).length := by
      have h := congrArg List.length (defs_list_eq_of_map hm1 hm2); simp only [List.length_map] at h; omega
    let d2 := ((l2.flatMap (·.2)).flatMap Bound.defs)[k]'hk2
    d1.1 = d2.1 ∧ cA.readReg d1.2 = cB.readReg d2.2 := by
  have hfM : (l1.flatMap (·.2)).map (Bound.map Prod.fst) = (l2.flatMap (·.2)).map (Bound.map Prod.fst) := by
    have h1 : (l1.flatMap (·.2)).map (Bound.map Prod.fst) = bp0.flatMap (·.2) := by
      rw [← hm1]; simp [List.flatMap_map, List.map_flatMap]
    have h2 : (l2.flatMap (·.2)).map (Bound.map Prod.fst) = bp0.flatMap (·.2) := by
      rw [← hm2]; simp [List.flatMap_map, List.map_flatMap]
    exact h1.trans h2.symm
  have hlenT : ((l1.flatMap (·.2)).flatMap Bound.taken).length = ((l2.flatMap (·.2)).flatMap Bound.taken).length := by
    have : ∀ {a b : List (Bound (VReg × GPR))}, a.map (Bound.map Prod.fst) = b.map (Bound.map Prod.fst) →
        (a.flatMap Bound.taken).length = (b.flatMap Bound.taken).length := by
      intro a b h; induction a generalizing b with
      | nil => cases b <;> simp at h ⊢
      | cons x xs ih => cases b with | nil => simp at h | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp [List.flatMap_cons, bound_taken_length_eq h.1, ih h.2]
    exact this hfM
  have hbiL := list_map_eq_of_flatMap_pairMap hlenT htkL1 [] [] [] [] hfM (by simp) (by simp) rfl
  obtain ⟨hfst, hsnd⟩ := defs_pair_all hfM
    (fun x hx => by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hx; exact hal1 ap hap x hba)
    (fun y hy => by obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hy; exact hal2 ap hap y hba)
    hnf1 hbiL k hk
  exact ⟨hfst, by rw [← hsnd]; exact hval _ (List.getElem_mem hk)⟩

private theorem trySplice_unpack {parts1 parts2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    {z c : VReg} (hspl : trySplice parts1 z parts2 = some (fused, c)) :
    ∃ p1 q0 q0Defs q0Args p2Rest,
      parts1 = p1 ++ [(X86.Op.setccM .unsignedLt, [c], [])] ∧
      parts2 = (cmpMR64, [], [.r z, .r c]) :: (q0, q0Defs, q0Args) :: p2Rest ∧
      fused = p1 ++ (q0, q0Defs, q0Args) :: p2Rest ∧
      z ≠ c ∧
      isCarryContOp q0 = true ∧
      c ∉ ((q0, q0Defs, q0Args) :: p2Rest).flatMap (fun p => xargsRegs p.2.2) ∧
      z ∉ ((q0, q0Defs, q0Args) :: p2Rest).flatMap (fun p => xargsRegs p.2.2) ∧
      chainSpliceOk parts1 = true ∧
      chainSpliceOk parts2 = true ∧
      chainSpliceOk fused = true := by
  unfold trySplice at hspl
  cases hsp1 : splitTrailingSetb parts1 with
  | none => simp [hsp1] at hspl
  | some r1 =>
    obtain ⟨p1, c1⟩ := r1
    cases parts2 with
    | nil => simp [hsp1] at hspl
    | cons cmpPart p2 =>
      rcases cmpPart with ⟨oCmp, dsCmp, argsCmp⟩
      cases dsCmp with
      | cons _ _ => simp [hsp1] at hspl
      | nil =>
        cases argsCmp with
        | nil => simp [hsp1] at hspl
        | cons a1 restA =>
          cases a1 with
          | m _ | i _ => simp [hsp1] at hspl
          | r z' =>
            cases restA with
            | nil => simp [hsp1] at hspl
            | cons a2 restA2 =>
              cases a2 with
              | m _ | i _ => simp [hsp1] at hspl
              | r c' =>
                cases restA2 with
                | cons _ _ => simp [hsp1] at hspl
                | nil =>
                  simp only [hsp1] at hspl
                  split at hspl
                  · rename_i hcond1
                    cases p2 with
                    | nil => simp at hspl
                    | cons q0Part p2Rest =>
                      rcases q0Part with ⟨q0, q0Defs, q0Args⟩
                      simp only at hspl
                      split at hspl
                      · rename_i hcond2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hspl
                        obtain ⟨rfl, rfl⟩ := hspl
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond1 hcond2
                        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hzc⟩, _⟩ := hcond1
                        obtain ⟨⟨⟨⟨⟨⟨hq0, _⟩, hcNotP2U⟩, hzNotP2U⟩, hok1⟩, hok2⟩, hok12⟩ := hcond2
                        exact ⟨p1, q0, q0Defs, q0Args, p2Rest, splitTrailingSetb_spec hsp1, rfl, rfl, hzc, hq0,
                          (fun hm => by rw [List.contains_iff_mem.2 hm] at hcNotP2U; cases hcNotP2U),
                          (fun hm => by rw [List.contains_iff_mem.2 hm] at hzNotP2U; cases hzNotP2U),
                          hok1, hok2, hok12⟩
                      · simp at hspl
                  · simp at hspl

private theorem bindParts_setb_eq (c : VReg) :
    bindParts [(X86.Op.setccM .unsignedLt, [c], [])] =
      some [(X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) c])] := rfl

private theorem bindRow_cmp_eq (z c : VReg) :
    bindRow cmpMR64 [] [.r z, .r c] =
      some [Bound.input (X86.Table.rmSlot .w64 .read) (.r z),
            Bound.input (X86.Table.regSlot .w64 .read) (.r c)] := rfl

private theorem mapM_args_setb_eq (c : VReg) (rc : GPR) :
    [(X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])].mapM APart.args =
      some [(X86.Op.setccM .unsignedLt, [.reg rc])] := rfl

private theorem mapM_args_cmp_eq (z c : VReg) (rz rc2 : GPR) :
    APart.args (cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (z, rz)),
      Bound.input (X86.Table.regSlot .w64 .read) (.r (c, rc2))]) =
      some (cmpMR64, [.reg rz, .reg rc2]) := rfl

private theorem mapM_length_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | a :: as, ys, h => by
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨y, _, ys', hys', rfl⟩ := h
      simp [mapM_length_eq hys']

/-- Core carry-chain splice correctness: `[.chain parts1, .zero z, .chain parts2]`
refines to `[.chain fused]` modulo `EnvEq [c, z]` when `trySplice` succeeds. -/
private theorem splice_carry_chain {parts1 parts2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    {z c : VReg} (hspl : trySplice parts1 z parts2 = some (fused, c))
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (h : execXmmSeq ρ xmms mem ctx [.chain parts1, .zero z, .chain parts2] = some (ρ', xmms', mem')) :
    ∃ ρ'', Inst.execXmm ρ xmms mem ctx (.chain fused) = some (ρ'', xmms', mem') ∧ EnvEq [c, z] ρ' ρ'' := by
  obtain ⟨p1, q0, q0Defs, q0Args, p2Rest, hp1Eq, rfl, rfl, hzc, hq0, hcNotP2U, hzNotP2U, hok1, hok2, hok12⟩ :=
    trySplice_unpack hspl
  -- Unpack the 3-step execution in `h`
  simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ρ1, xm1, m1⟩, hc1, ⟨ρ1z, xm1z, m1z⟩, hz1, ⟨ρ2, xm2, m2⟩, hc2, rfl, rfl, rfl⟩ := h
  have hnvC : ∀ {ps : List (X86.Op × List VReg × List (XArg VReg))} (v : VecInst VReg), Inst.chain ps ≠ .vec v :=
    fun _ e => by cases e
  have hn16C : ∀ {ps : List (X86.Op × List VReg × List (XArg VReg))} vop d s1 s2, Inst.chain ps ≠ .vec16 vop d s1 s2 :=
    fun _ _ _ _ e => by cases e
  rw [execXmm_nonvec hnvC hn16C, Option.map_eq_some_iff] at hc1
  obtain ⟨⟨ρ1', m1'⟩, hc1', heq1⟩ := hc1
  simp only [Prod.mk.injEq] at heq1
  obtain ⟨h11, h12, h13⟩ := heq1
  cases h11.symm; cases h12.symm; cases h13.symm
  have hzEq : Inst.execXmm ρ1 xmms m1 ctx (.zero z) = some (ρ1.insert z 0, xmms, m1) := by
    rw [execXmm_nonvec (fun _ e => by cases e) (fun _ _ _ _ e => by cases e), exec_zero]; rfl
  rw [hzEq] at hz1
  simp only [Option.some.injEq, Prod.mk.injEq] at hz1
  obtain ⟨h21, h22, h23⟩ := hz1
  cases h21.symm; cases h22.symm; cases h23.symm
  rw [execXmm_nonvec hnvC hn16C, Option.map_eq_some_iff] at hc2
  obtain ⟨⟨ρ2', m2'⟩, hc2', heq2⟩ := hc2
  simp only [Prod.mk.injEq] at heq2
  obtain ⟨h31, h32, h33⟩ := heq2
  cases h31.symm; cases h32.symm; cases h33.symm
  -- Extract metadata and bindParts for parts1, parts2, fused
  obtain ⟨bp1Full, hbp1Full, hmeta1, hfix1, hneed1, hnd1, hdisj1⟩ := bindParts_meta_of_spliceOk hok1
  obtain ⟨bp2Full, hbp2Full, hmeta2, hfix2, hneed2, hnd2, hdisj2⟩ := bindParts_meta_of_spliceOk hok2
  obtain ⟨bp12, hbp12, hmeta12, hfix12, hneed12, hnd12, hdisj12⟩ := bindParts_meta_of_spliceOk hok12
  rw [hp1Eq, bindParts_append] at hbp1Full
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbp1Full
  obtain ⟨bp1, hbp1, bpSetb, hbpSetb, rfl⟩ := hbp1Full
  have hsetbVal : bpSetb = [(X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) c])] := by
    rw [bindParts_setb_eq] at hbpSetb; exact Option.some.inj hbpSetb.symm
  subst hsetbVal
  have hbp2Split : ∃ bp2, bindParts ((q0, q0Defs, q0Args) :: p2Rest) = some bp2 ∧
      bp2Full = (cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r z),
        Bound.input (X86.Table.regSlot .w64 .read) (.r c)]) :: bp2 := by
    unfold bindParts at hbp2Full
    rw [List.mapM_cons] at hbp2Full
    simp only [bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at hbp2Full
    obtain ⟨_, ⟨bsCmp, hbsCmp, rfl⟩, bp2, hbp2, rfl⟩ := hbp2Full
    rw [bindRow_cmp_eq] at hbsCmp
    cases Option.some.inj hbsCmp
    exact ⟨bp2, hbp2, rfl⟩
  obtain ⟨bp2, hbp2, rfl⟩ := hbp2Split
  have hbp12Eq : bp12 = bp1 ++ bp2 := by
    rw [bindParts_append, hbp1, hbp2] at hbp12; simp at hbp12; exact hbp12.symm
  subst hbp12Eq
  -- Unpack execBound in hc1' and hc2'
  simp only [Inst.exec, hp1Eq, bindParts_append, hbp1, hbpSetb, bind,
    Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hc1'
  obtain ⟨⟨ρ1b, m1b, fl1Out⟩, heb1, hρ1b, hm1b⟩ := hc1'
  dsimp only at hρ1b hm1b; subst ρ1b; subst m1b
  simp only [Inst.exec, hbp2Full, bind, Option.bind_some, Option.bind_eq_some_iff, pure,
    Option.some.injEq, Prod.mk.injEq] at hc2'
  obtain ⟨⟨ρ2b, m2b, fl2Out⟩, heb2, hρ2b, hm2b⟩ := hc2'
  dsimp only at hρ2b hm2b; subst ρ2b; subst m2b
  have hdef1 := execBound_uses_defined heb1
  have hdef2 := execBound_uses_defined heb2
  have hfixedRegs_eq : ∀ (ps : List (X86.Op × List (Bound VReg))),
      fixedRegs ps = (ps.flatMap (·.2)).filterMap Bound.fixed? := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      show p.2.filterMap Bound.fixed? ++ fixedRegs ps =
        ((p.2 ++ ps.flatMap (·.2)).filterMap Bound.fixed?)
      rw [List.filterMap_append, ih]
  -- Run `execBound_run` on c1 and c2
  obtain ⟨aps1Full, margs1Full, core1, hmap1F, ha1F, hargs1F, hmem1F, hctx1F, htk1F, htkm1F, huse1F, hout1F, hrun1F⟩ :=
    execBound_run (parts := bp1 ++ [(X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) c])])
      (ρ := ρ) (mem := mem) (ctx := ctx)
      (by have hsc : (scratch.filter (!(fixedRegs (bp1 ++ [(X86.Op.setccM .unsignedLt,
              [Bound.output (X86.Table.rmSlot .w8 .write) c])])).contains ·)).length = 14 := by
            rw [hfixedRegs_eq, hfix1]; decide
          omega)
      hdef1 (fixedUse_nodup_of_fixed_nil hfix1)
  obtain ⟨aps2Full, margs2Full, core2, hmap2F, ha2F, hargs2F, hmem2F, hctx2F, htk2F, htkm2F, huse2F, hout2F, hrun2F⟩ :=
    execBound_run (parts := (cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r z),
        Bound.input (X86.Table.regSlot .w64 .read) (.r c)]) :: bp2)
      (ρ := ρ1.insert z 0) (mem := m1) (ctx := ctx)
      (by have hsc : (scratch.filter (!(fixedRegs ((cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r z),
              Bound.input (X86.Table.regSlot .w64 .read) (.r c)]) :: bp2)).contains ·)).length = 14 := by
            rw [hfixedRegs_eq, hfix2]; decide
          omega)
      hdef2 (fixedUse_nodup_of_fixed_nil hfix2)
  -- Split aps1Full = aps1 ++ [apSetb], margs1Full = margs1 ++ [(setb, [.reg rc])]
  obtain ⟨aps1, apSetbL, rfl, hmap1, hmapSetb⟩ := List.map_eq_append_iff.1 hmap1F
  obtain ⟨apSetb, rfl⟩ : ∃ a, apSetbL = [a] := by
    cases apSetbL with | nil => simp at hmapSetb | cons a r => cases r with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hmapSetb
  simp only [List.map_singleton, List.cons.injEq, Prod.mk.injEq, and_true] at hmapSetb
  obtain ⟨hsetbOp, hsetbBs⟩ := hmapSetb
  obtain ⟨rc, hsetbB⟩ : ∃ rc, apSetb.2 = [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)] := by
    rcases apSetb with ⟨oS, bsS⟩
    cases bsS with
    | nil => simp at hsetbBs
    | cons b0 r0 =>
      cases r0 with
      | cons _ _ => simp at hsetbBs
      | nil =>
        simp only [List.map_singleton, List.cons.injEq, and_true] at hsetbBs
        cases b0 with
        | output s q => simp only [Bound.map, Bound.output.injEq] at hsetbBs; obtain ⟨rfl, rfl⟩ := hsetbBs; exact ⟨q.2, rfl⟩
        | _ => simp [Bound.map] at hsetbBs
  have hapSetbEq : apSetb = (X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)]) :=
    Prod.ext hsetbOp hsetbB
  subst hapSetbEq
  rw [List.mapM_append] at hargs1F
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs1F
  obtain ⟨margs1, hmargs1, mSetb, hmSetb, rfl⟩ := hargs1F
  have hmSetbEq : mSetb = [(X86.Op.setccM .unsignedLt, [.reg rc])] := by
    rw [mapM_args_setb_eq] at hmSetb; exact Option.some.inj hmSetb.symm
  subst hmSetbEq
  -- Execute c1 = bp1 ++ [setb] to extract d1, fl1, cf
  rw [hrun1F] at heb1
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at heb1
  obtain ⟨⟨core1', fl1End⟩, hrows1Full, hρ1Eq, hm1Eq, rfl⟩ := heb1
  rw [execRows_eq, List.foldlM_append] at hrows1Full
  simp only [bind, Option.bind_eq_some_iff] at hrows1Full
  obtain ⟨⟨d1, fl1⟩, hrows1, hsetbRun⟩ := hrows1Full
  have hsetbStep : rowStep (d1, fl1) (X86.Op.setccM .unsignedLt, [.reg rc]) = some (core1', fl1End) := by
    simpa [List.foldlM_cons, List.foldlM_nil, bind] using hsetbRun
  have hfx1' : (bp1.flatMap (·.2)).filterMap Bound.fixed? = [] := by
    have h := hfix1
    simp only [List.flatMap_append, List.filterMap_append, List.append_eq_nil_iff] at h
    exact h.1
  have hfx2' : (bp2.flatMap (·.2)).filterMap Bound.fixed? = [] := by
    have h := hfix2
    simp only [List.flatMap_cons, List.filterMap_append, List.append_eq_nil_iff] at h
    exact h.2
  have hnf1 : ∀ b ∈ aps1.flatMap (·.2), b.fixed? = none := noFixed_of_map_fixed_nil hmap1 hfx1'
  have hrc0 : core1.readReg rc = 0 :=
    hout1F (Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)) (by simp) (c, rc) (by simp [Bound.outputs])
  have htk1Split : ((aps1.flatMap (·.2)).flatMap Bound.taken).Nodup ∧
      rc ∉ (aps1.flatMap (·.2)).flatMap Bound.taken := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bound.taken, List.nodup_append, List.mem_singleton] at htk1F
    exact ⟨htk1F.1, fun hm => htk1F.2.2 rc hm rc rfl rfl⟩
  have hmetaP1 : ∀ p ∈ p1, (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ (X86.desc p.1).implicit = [] :=
    fun p hp => hmeta1 p (hp1Eq ▸ List.mem_append_left _ hp)
  have h15_1F : ∀ r ∈ ((aps1 ++ [(X86.Op.setccM .unsignedLt, [Bound.output (X86.Table.rmSlot .w8 .write) (c, rc)])]).flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := by
    intro r hr; obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.1 hr
    intro e; subst e; exact r15_not_mem_scratch (htkm1F b hb .r15 hrb).1
  have h15_1 : ∀ r ∈ (aps1.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 :=
    fun r hr => h15_1F r (by simp [hr])
  have hrcD1 : d1.readReg rc = 0 := by
    obtain ⟨_, _, _, _, hfr1Self, _⟩ := rows_corr_placed hbp1 hmetaP1 hmap1 hmap1
      (fun ap hap => ha1F ap (by simp [hap])) (fun ap hap => ha1F ap (by simp [hap]))
      hmargs1 hmargs1 htk1Split.1 htk1Split.1 h15_1 h15_1 rfl rfl
      (fun q1 q2 hq1 _ _ hpm => by
        obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem (use_in_taken_of_noFixed hnf1 hq1)
        rw [← hiq] at hpm ⊢; rw [pairMap_mem rfl htk1Split.1 hi] at hpm; rw [hpm])
      (fun b hb hn q hq => by
        cases b with
        | output s _ => simp [Bound.defs] at hq; subst hq; exact hout1F (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
        | _ => simp [Bound.narrowOutput] at hn)
      (fun b hb hn q hq => by
        cases b with
        | output s _ => simp [Bound.defs] at hq; subst hq; exact hout1F (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
        | _ => simp [Bound.narrowOutput] at hn)
      hrows1
    rw [hfr1Self rc (fun hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact htk1Split.2 (def_in_taken_of_noFixed (fun ap hap => ha1F ap (by simp [hap])) hnf1 hq)), hrc0]
  obtain ⟨cf, hfl1Cf, hrcVal, hsetbMem, hsetbFr⟩ := setb_row_spec hrcD1 hsetbStep
  have hρ1c : ρ1[c]? = some (if cf then 1 else 0) := by
    rw [← hρ1Eq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bound.defs,
      List.map_append, List.map_singleton]
    rw [readBack_append]
    simp only [readBack, List.foldl_cons, List.foldl_nil, Std.HashMap.getElem?_insert_self, Option.some.injEq]
    exact hrcVal
  have hρ1z_z : (ρ1.insert z 0)[z]? = some 0 := Std.HashMap.getElem?_insert_self
  have hρ1z_c : (ρ1.insert z 0)[c]? = some (if cf then 1 else 0) := by
    rw [Std.HashMap.getElem?_insert, beq_false_of_ne hzc]; exact hρ1c
  have hρ1AgreeBp2 : ∀ u ∈ (bp2.flatMap (·.2)).flatMap Bound.uses, (ρ1.insert z 0)[u]? = ρ[u]? := by
    intro u hu
    obtain ⟨hu2, _, _, _⟩ := bindParts_uses_defs_nomem hbp2
    have huP2 : u ∈ ((q0, q0Defs, q0Args) :: p2Rest).flatMap (fun p => xargsRegs p.2.2) := hu2 u hu
    have hneZ : z ≠ u := fun e => hzNotP2U (e ▸ huP2)
    have hneC : c ≠ u := fun e => hcNotP2U (e ▸ huP2)
    rw [Std.HashMap.getElem?_insert, beq_false_of_ne hneZ, ← hρ1Eq]
    apply readBack_not_mem
    intro hm
    simp only [List.map_map, Function.comp_def, List.mem_map] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bound.defs, List.mem_append, List.mem_singleton] at hq
    rcases hq with hqp1 | hqc
    · have hqd : q.1 ∈ (bp1.flatMap (·.2)).flatMap Bound.defs := by
        obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hqp1
        have hbm : b.map Prod.fst ∈ bp1.flatMap (·.2) := by
          rw [← hmap1]; simp only [List.flatMap_map, List.mem_flatMap]
          obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb; exact ⟨ap, hap, List.mem_map_of_mem hba⟩
        exact List.mem_flatMap.2 ⟨b.map Prod.fst, hbm, by rw [Bound.defs_map]; exact List.mem_map_of_mem hqb⟩
      obtain ⟨_, hd1, _, _⟩ := bindParts_uses_defs_nomem hbp1
      exact hdisj12 q.1 (by rw [List.flatMap_append]; exact List.mem_append_left _ (hd1 q.1 hqd))
        (by rw [List.flatMap_append]; exact List.mem_append_right _ huP2)
    · exact hneC (congrArg Prod.fst hqc).symm
  have hdef12 : ∀ x ∈ ((bp1 ++ bp2).flatMap (·.2)).flatMap Bound.uses, ∃ w, ρ[x]? = some w := by
    intro x hx; simp only [List.flatMap_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hdef1 x (by simp [h1])
    · rw [← hρ1AgreeBp2 x h2]; exact hdef2 x (by simp [h2])
  -- Run `execBound_run` on fused `bp1 ++ bp2`
  obtain ⟨aps12, margs12, core12, hmap12, ha12, hargs12, hmem12, hctx12, htk12, htkm12, huse12, hout12, hrun12⟩ :=
    execBound_run (parts := bp1 ++ bp2) (ρ := ρ) (mem := mem) (ctx := ctx)
      (by have hsc : (scratch.filter (!(fixedRegs (bp1 ++ bp2)).contains ·)).length = 14 := by
            rw [hfixedRegs_eq, hfix12]; decide
          omega)
      hdef12 (fixedUse_nodup_of_fixed_nil hfix12)
  obtain ⟨aps12_1, aps12_2, rfl, hmap12_1, hmap12_2⟩ := List.map_eq_append_iff.1 hmap12
  rw [List.mapM_append] at hargs12
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs12
  obtain ⟨margs12_1, hmargs12_1, margs12_2, hmargs12_2, rfl⟩ := hargs12
  have htk12Split := List.nodup_append.1 (by simpa [List.flatMap_append] using htk12)
  have h15_12 : ∀ r ∈ ((aps12_1 ++ aps12_2).flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := by
    intro r hr; obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.1 hr
    intro e; subst e; exact r15_not_mem_scratch (htkm12 b hb .r15 hrb).1
  have h15_12_1 : ∀ r ∈ (aps12_1.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := fun r hr => h15_12 r (by simp [hr])
  have h15_12_2 : ∀ r ∈ (aps12_2.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := fun r hr => h15_12 r (by simp [hr])
  have hnf12_1 : ∀ b ∈ aps12_1.flatMap (·.2), b.fixed? = none := noFixed_of_map_fixed_nil hmap12_1 hfx1'
  have hnf12_2 : ∀ b ∈ aps12_2.flatMap (·.2), b.fixed? = none := noFixed_of_map_fixed_nil hmap12_2 hfx2'
  -- Step A: run bp1 in core12 via `rows_corr_placed`
  have huse1_eq : ∀ q₁ q₂, q₁ ∈ (aps1.flatMap (·.2)).flatMap Bound.uses →
      q₂ ∈ (aps12_1.flatMap (·.2)).flatMap Bound.uses → q₁.1 = q₂.1 →
      pairMap ((aps1.flatMap (·.2)).flatMap Bound.taken) ((aps12_1.flatMap (·.2)).flatMap Bound.taken) q₁.2 = q₂.2 →
      core1.readReg q₁.2 = core12.readReg q₂.2 := by
    intro q₁ q₂ hq₁ hq₂ hv _
    have h1 := huse1F q₁ (by simp [hq₁]) (h15_1 q₁.2 (use_in_taken_of_noFixed hnf1 hq₁))
    have h2 := huse12 q₂ (by simp [hq₂]) (h15_12_1 q₂.2 (use_in_taken_of_noFixed hnf12_1 hq₂))
    rw [hv] at h1; exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨d12, hrows12_1, hmem12_1, hdefs12_1, _, hfr12_1⟩ :=
    rows_corr_placed hbp1 hmetaP1 hmap1 hmap12_1
      (fun ap hap => ha1F ap (by simp [hap])) (fun ap hap => ha12 ap (by simp [hap]))
      hmargs1 hmargs12_1 htk1Split.1 htk12Split.1 h15_1 h15_12_1
      (hmem1F.trans hmem12.symm) (hctx1F.trans hctx12.symm) huse1_eq
      (fun b hb hn q hq => by
        cases b with
        | output s _ => simp [Bound.defs] at hq; subst hq; exact hout1F (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
        | _ => simp [Bound.narrowOutput] at hn)
      (fun b hb hn q hq => by
        cases b with
        | output s _ => simp [Bound.defs] at hq; subst hq; exact hout12 (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
        | _ => simp [Bound.narrowOutput] at hn)
      hrows1
  -- Step B: unpack c2 = cmp :: bp2
  cases aps2Full with
  | nil => simp at hmap2F
  | cons apCmp aps2 =>
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap2F
    obtain ⟨⟨hcmpOp, hcmpBs⟩, hmap2⟩ := hmap2F
    obtain ⟨rz, rc2, hcmpB⟩ : ∃ rz rc2, apCmp.2 =
        [Bound.input (X86.Table.rmSlot .w64 .read) (.r (z, rz)),
         Bound.input (X86.Table.regSlot .w64 .read) (.r (c, rc2))] := by
      rcases apCmp with ⟨oC, bsC⟩
      rcases bsC with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false] at hcmpBs
      cases b0 <;> cases b1 <;>
        simp only [Bound.map, Bound.input.injEq, reduceCtorEq, false_and, and_false] at hcmpBs
      rename_i a0 _ a1
      cases a0 <;> cases a1 <;>
        simp only [XArg.map, XArg.r.injEq, reduceCtorEq, false_and, and_false] at hcmpBs
      rename_i p0 p1
      rcases p0 with ⟨v0, r0⟩; rcases p1 with ⟨v1, r1⟩
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hcmpBs; exact ⟨r0, r1, rfl⟩
    have hapCmpEq : apCmp = (cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (z, rz)),
        Bound.input (X86.Table.regSlot .w64 .read) (.r (c, rc2))]) := Prod.ext hcmpOp hcmpB
    subst hapCmpEq
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hargs2F
    obtain ⟨mCmp, hmCmp, margs2, hmargs2, rfl⟩ := hargs2F
    have hmCmpEq : mCmp = (cmpMR64, [.reg rz, .reg rc2]) := by
      rw [mapM_args_cmp_eq] at hmCmp; exact Option.some.inj hmCmp.symm
    subst hmCmpEq
    rw [hrun2F] at heb2
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at heb2
    obtain ⟨⟨core2', fl2End⟩, hrows2Full, hρ2Eq, hm2Eq, rfl⟩ := heb2
    rw [execRows_eq, List.foldlM_cons] at hrows2Full
    simp only [bind, Option.bind_eq_some_iff] at hrows2Full
    obtain ⟨⟨core2Cmp, flCmp⟩, hcmpStep, hrows2⟩ := hrows2Full
    have h15_2F : ∀ r ∈ (((cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (z, rz)),
        Bound.input (X86.Table.regSlot .w64 .read) (.r (c, rc2))]) :: aps2).flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := by
      intro r hr; obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.1 hr
      intro e; subst e; exact r15_not_mem_scratch (htkm2F b hb .r15 hrb).1
    have hrzVal : core2.readReg rz = 0 := by
      have h1 := huse2F (z, rz) (by simp [Bound.uses, XArg.regs]) (h15_2F rz (by simp [Bound.taken, XArg.regs]))
      rw [hρ1z_z] at h1; exact (Option.some.inj h1).symm
    have hrc2Val : core2.readReg rc2 = if cf then 1 else 0 := by
      have h1 := huse2F (c, rc2) (by simp [Bound.uses, XArg.regs]) (h15_2F rc2 (by simp [Bound.taken, XArg.regs]))
      rw [hρ1z_c] at h1; exact (Option.some.inj h1).symm
    obtain ⟨hcore2Eq, hflCmpCf⟩ := cmp_row_spec hrzVal hrc2Val hcmpStep
    subst core2Cmp
    have hrows2_fl1 : margs2.foldlM rowStep (core2, fl1) = some (core2', fl2End) := by
      cases margs2 with
      | nil =>
        have hlenM : ([] : List _).length = aps2.length := mapM_length_eq hmargs2
        have hlenA : aps2.length = bp2.length := by have := congrArg List.length hmap2; simp only [List.length_map] at this; exact this
        simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          pure, Option.some.injEq] at hbp2
        obtain ⟨_, _, _, _, hbp2Eq⟩ := hbp2; rw [← hbp2Eq] at hlenA; simp at hlenA hlenM; omega
      | cons m0 mRest =>
        have hm0Op : m0.1 = q0 := by
          simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff,
            Option.map_eq_some_iff, pure, Option.some.injEq] at hbp2
          obtain ⟨_, ⟨_, _, rfl⟩, _, _, hbp2Eq⟩ := hbp2
          cases aps2 with
          | nil => rw [← hbp2Eq] at hmap2; simp at hmap2
          | cons ap0 _ =>
            rcases ap0 with ⟨op0, bs0⟩
            rw [← hbp2Eq] at hmap2
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap2
            simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, List.cons.injEq] at hmargs2
            obtain ⟨m0', hm0', _, _, rfl, _⟩ := hmargs2
            cases hs : slotArgs some some (bs0.map (Bound.map Prod.snd)) with
            | none => simp [APart.args, hs] at hm0'
            | some args0 =>
              simp [APart.args, hs] at hm0'
              subst hm0'; exact hmap2.1.1
        simp only [List.foldlM_cons, bind] at hrows2 ⊢
        have hstepEq : rowStep (core2, fl1) m0 = rowStep (core2, flCmp) m0 :=
          execRow_carryCont_flags (hm0Op ▸ hq0) (hfl1Cf.trans hflCmpCf.symm)
        rw [hstepEq]; exact hrows2
    -- Step C: run bp2 in (d12, fl1) via `rows_corr_placed`
    have hnf2 : ∀ b ∈ aps2.flatMap (·.2), b.fixed? = none := noFixed_of_map_fixed_nil hmap2 hfx2'
    have htk2Split : ((aps2.flatMap (·.2)).flatMap Bound.taken).Nodup := by
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        Bound.taken, XArg.regs, List.map_singleton, List.singleton_append] at htk2F
      exact (List.nodup_cons.1 (List.nodup_cons.1 htk2F).2).2
    have h15_2 : ∀ r ∈ (aps2.flatMap (·.2)).flatMap Bound.taken, r ≠ .r15 := fun r hr => h15_2F r (by simp [hr])
    have hmetaP2 : ∀ p ∈ ((q0, q0Defs, q0Args) :: p2Rest),
        (X86.desc p.1).stack = .none ∧ (X86.desc p.1).vecSem = none ∧ (X86.desc p.1).implicit = [] :=
      fun p hp => hmeta2 p (.tail _ hp)
    have hd12Reg2 : ∀ r ∈ (aps12_2.flatMap (·.2)).flatMap Bound.taken, d12.readReg r = core12.readReg r := by
      intro r hr; refine hfr12_1 r fun hm => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact htk12Split.2.2 q.2 (def_in_taken_of_noFixed (fun ap hap => ha12 ap (by simp [hap])) hnf12_1 hq) q.2 hr rfl
    have hd12Ctx : d12.readReg .r15 = ctx := by
      rw [hfr12_1 .r15 (fun hm => by
        obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
        exact h15_12_1 q.2 (def_in_taken_of_noFixed (fun ap hap => ha12 ap (by simp [hap])) hnf12_1 hq) he), hctx12]
    have hmem2_eq : core2.memory = d12.memory := by rw [hmem2F, ← hm1Eq, hsetbMem, hmem12_1]
    have huse2_eq : ∀ q₁ q₂, q₁ ∈ (aps2.flatMap (·.2)).flatMap Bound.uses →
        q₂ ∈ (aps12_2.flatMap (·.2)).flatMap Bound.uses → q₁.1 = q₂.1 →
        pairMap ((aps2.flatMap (·.2)).flatMap Bound.taken) ((aps12_2.flatMap (·.2)).flatMap Bound.taken) q₁.2 = q₂.2 →
        core2.readReg q₁.2 = d12.readReg q₂.2 := by
      intro q₁ q₂ hq₁ hq₂ hv _
      have hq1t := use_in_taken_of_noFixed hnf2 hq₁
      have hq2t := use_in_taken_of_noFixed hnf12_2 hq₂
      have h1 := huse2F q₁ (by simp [hq₁]) (h15_2 q₁.2 hq1t)
      have h2 := huse12 q₂ (by simp [hq₂]) (h15_12_2 q₂.2 hq2t)
      have hq2bp : q₂.1 ∈ (bp2.flatMap (·.2)).flatMap Bound.uses := by
        obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq₂
        have hbm : b.map Prod.fst ∈ bp2.flatMap (·.2) := by
          rw [← hmap12_2]; simp only [List.flatMap_map, List.mem_flatMap]
          obtain ⟨ap, hap, hba⟩ := List.mem_flatMap.1 hb; exact ⟨ap, hap, List.mem_map_of_mem hba⟩
        exact List.mem_flatMap.2 ⟨b.map Prod.fst, hbm, by rw [Bound.uses_map]; exact List.mem_map_of_mem hqb⟩
      rw [hv, hρ1AgreeBp2 q₂.1 hq2bp] at h1
      rw [hd12Reg2 q₂.2 hq2t]
      exact Option.some.inj (h1.symm.trans h2)
    obtain ⟨core12', hrows12_2, hmem12_2, hdefs12_2, _, hfr12_2⟩ :=
      rows_corr_placed hbp2 hmetaP2 hmap2 hmap12_2
        (fun ap hap => ha2F ap (by simp [hap])) (fun ap hap => ha12 ap (by simp [hap]))
        hmargs2 hmargs12_2 htk2Split htk12Split.2.1 h15_2 h15_12_2
        hmem2_eq (hctx2F.trans hd12Ctx.symm) huse2_eq
        (fun b hb hn q hq => by
          cases b with
          | output s _ => simp [Bound.defs] at hq; subst hq; exact hout2F (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
          | _ => simp [Bound.narrowOutput] at hn)
        (fun b hb hn q hq => by
          cases b with
          | output s _ =>
            simp [Bound.defs] at hq; subst hq
            rw [hd12Reg2 q.2 (List.mem_flatMap.2 ⟨_, hb, by simp [Bound.taken]⟩)]
            exact hout12 (Bound.output s q) (by simp [hb]) q (by simp [Bound.outputs])
          | _ => simp [Bound.narrowOutput] at hn)
        hrows2_fl1
    -- Step D: combine margs12_1 ++ margs12_2 in execBound for fused
    have hrows12 : execRows (margs12_1 ++ margs12_2) core12 = some (core12', fl2End) := by
      rw [execRows_eq, List.foldlM_append, hrows12_1]; exact hrows12_2
    let ρ12 := readBack core12' ρ ((((aps12_1 ++ aps12_2).flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, q.2))
    have h12Exec : Inst.execXmm ρ xmms mem ctx (.chain (p1 ++ (q0, q0Defs, q0Args) :: p2Rest)) =
        some (ρ12, xmms, m2) := by
      rw [execXmm_nonvec hnvC hn16C]
      have hex12 : Inst.exec ρ mem ctx (.chain (p1 ++ (q0, q0Defs, q0Args) :: p2Rest)) = some (ρ12, m2) := by
        simp only [Inst.exec, bindParts_append, hbp1, hbp2, bind, Option.bind_some,
          hrun12, hrows12, Option.map_some, pure, Option.some.injEq, Prod.mk.injEq]
        exact ⟨rfl, hmem12_2.symm.trans hm2Eq⟩
      rw [hex12]; rfl
    refine ⟨ρ12, h12Exec, fun u hu => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨huc, huz⟩ := hu
    have hcore12'_reg1 : ∀ q ∈ (aps12_1.flatMap (·.2)).flatMap Bound.defs, core12'.readReg q.2 = d12.readReg q.2 := by
      intro q hq; refine hfr12_2 q.2 fun hm => ?_
      obtain ⟨q2, hq2, heq⟩ := List.mem_map.1 hm
      exact htk12Split.2.2 q.2 (def_in_taken_of_noFixed (fun ap hap => ha12 ap (by simp [hap])) hnf12_1 hq)
        q2.2 (def_in_taken_of_noFixed (fun ap hap => ha12 ap (by simp [hap])) hnf12_2 hq2) heq.symm
    have hbp12DefsNd : ((((aps12_1 ++ aps12_2).flatMap (·.2)).flatMap Bound.defs).map Prod.fst).Nodup := by
      have hsub : (((aps12_1 ++ aps12_2).flatMap (·.2)).flatMap Bound.defs).map Prod.fst =
          ((bp1 ++ bp2).flatMap (·.2)).flatMap Bound.defs := by
        rw [flatMap_defs_map_fst, hmap12]
      rw [hsub, bindParts_defs_eq (ps := p1 ++ (q0, q0Defs, q0Args) :: p2Rest)
        (by rw [bindParts_append, hbp1, hbp2]; rfl)]
      exact hnd12
    have hnd12Split := List.nodup_append.1 (by simpa [List.flatMap_append, List.map_append] using hbp12DefsNd)
    have hnd1D : (((aps1.flatMap (·.2)).flatMap Bound.defs).map Prod.fst).Nodup := by
      rw [defs_list_eq_of_map hmap1 hmap12_1]; exact hnd12Split.1
    have hnd2D : (((aps2.flatMap (·.2)).flatMap Bound.defs).map Prod.fst).Nodup := by
      rw [defs_list_eq_of_map hmap2 hmap12_2]; exact hnd12Split.2.1
    by_cases hu2 : u ∈ ((aps2.flatMap (·.2)).flatMap Bound.defs).map Prod.fst
    · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu2
      have hk' : k < ((aps2.flatMap (·.2)).flatMap Bound.defs).length := by simpa using hk
      have hget2 := defCorr_of_placed hmap2 hmap12_2
        (fun ap hap => ha2F ap (by simp [hap])) (fun ap hap => ha12 ap (by simp [hap]))
        hnf2 htk2Split hdefs12_2 k hk'
      have hk12 : k < ((aps12_2.flatMap (·.2)).flatMap Bound.defs).length := by
        have := congrArg List.length (defs_list_eq_of_map hmap2 hmap12_2)
        simp only [List.length_map] at this; omega
      let d2 := ((aps2.flatMap (·.2)).flatMap Bound.defs)[k]'hk'
      let d12_2 := ((aps12_2.flatMap (·.2)).flatMap Bound.defs)[k]'hk12
      have hdu : d2.1 = u := by simpa [d2] using hku
      have hdu12 : d12_2.1 = u := hget2.1.symm.trans hdu
      have hL : ρ2[u]? = some (core2'.readReg d2.2) := by
        rw [← hρ2Eq]
        have hnd2' : (((((((cmpMR64, [Bound.input (X86.Table.rmSlot .w64 .read) (.r (z, rz)),
            Bound.input (X86.Table.regSlot .w64 .read) (.r (c, rc2))]) :: aps2).flatMap (·.2)).flatMap Bound.defs).map
            (fun q => (q.1, q.2))).map Prod.fst)).Nodup := by
          simpa [List.flatMap_cons, List.flatMap_append, Bound.defs, List.map_map, Function.comp_def] using hnd2D
        rw [← hdu]
        exact readBack_mem_nodup hnd2' (by
          simp only [List.flatMap_cons, List.flatMap_append, Bound.defs, List.nil_append, List.mem_map]
          exact ⟨d2, List.getElem_mem hk', rfl⟩)
      have hR : ρ12[u]? = some (core12'.readReg d12_2.2) := by
        rw [← hdu12]
        exact readBack_mem_nodup (by simpa [List.map_map, Function.comp_def] using hbp12DefsNd)
          (List.mem_map.2 ⟨d12_2, by simp only [List.flatMap_append, List.mem_append]; exact .inr (List.getElem_mem hk12), rfl⟩)
      rw [hL, hR, hget2.2]
    · have hu2_12 : u ∉ ((aps12_2.flatMap (·.2)).flatMap Bound.defs).map Prod.fst := by
        rwa [← defs_list_eq_of_map hmap2 hmap12_2]
      have hL2 : ρ2[u]? = (ρ1.insert z 0)[u]? := by
        rw [← hρ2Eq]; apply readBack_not_mem
        simpa [List.flatMap_cons, List.flatMap_append, Bound.defs, List.map_map, Function.comp_def] using hu2
      rw [hL2, Std.HashMap.getElem?_insert, beq_false_of_ne (Ne.symm huz)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hu1 : u ∈ ((aps1.flatMap (·.2)).flatMap Bound.defs).map Prod.fst
      · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu1
        have hk' : k < ((aps1.flatMap (·.2)).flatMap Bound.defs).length := by simpa using hk
        have hget1 := defCorr_of_placed hmap1 hmap12_1
          (fun ap hap => ha1F ap (by simp [hap])) (fun ap hap => ha12 ap (by simp [hap]))
          hnf1 htk1Split.1 hdefs12_1 k hk'
        have hk12 : k < ((aps12_1.flatMap (·.2)).flatMap Bound.defs).length := by
          have := congrArg List.length (defs_list_eq_of_map hmap1 hmap12_1)
          simp only [List.length_map] at this; omega
        let d1_0 := ((aps1.flatMap (·.2)).flatMap Bound.defs)[k]'hk'
        let d12_1 := ((aps12_1.flatMap (·.2)).flatMap Bound.defs)[k]'hk12
        have hdu : d1_0.1 = u := by simpa [d1_0] using hku
        have hdu12 : d12_1.1 = u := hget1.1.symm.trans hdu
        have hL1 : ρ1[u]? = some (d1.readReg d1_0.2) := by
          rw [← hρ1Eq]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Bound.defs, List.map_append, List.map_singleton]
          rw [readBack_append]
          change ((readBack core1' ρ (((aps1.flatMap (·.2)).flatMap Bound.defs).map
            fun q => (q.1, q.2))).insert c (core1'.readReg rc))[u]? = some (d1.readReg d1_0.2)
          rw [Std.HashMap.getElem?_insert, beq_false_of_ne (Ne.symm huc)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hdu]
          have hnd1D' : ((((aps1.flatMap (·.2)).flatMap Bound.defs).map fun q => (q.1, q.2)).map Prod.fst).Nodup := by
            simpa [List.map_map, Function.comp_def] using hnd1D
          have hmemD1 := readBack_mem_nodup (core := core1') (ρ := ρ) hnd1D'
            (List.mem_map.2 ⟨d1_0, List.getElem_mem hk', rfl⟩)
          rw [hmemD1]; congr 1
          exact hsetbFr d1_0.2 (fun e => htk1Split.2 (e ▸ def_in_taken_of_noFixed (fun ap hap => ha1F ap (by simp [hap])) hnf1 (List.getElem_mem hk')))
        have hR1 : ρ12[u]? = some (d12.readReg d12_1.2) := by
          rw [← hdu12]
          have hnd12' : (((((aps12_1 ++ aps12_2).flatMap (·.2)).flatMap Bound.defs).map
              fun q => (q.1, q.2)).map Prod.fst).Nodup := by
            simpa [List.map_map, Function.comp_def] using hbp12DefsNd
          have hmem12 := readBack_mem_nodup (core := core12') (ρ := ρ) hnd12'
            (List.mem_map.2 ⟨d12_1, by simp only [List.flatMap_append, List.mem_append]; exact .inl (List.getElem_mem hk12), rfl⟩)
          rw [hmem12, hcore12'_reg1 d12_1 (List.getElem_mem hk12)]
        rw [hL1, hR1, hget1.2]
      · have hu1_12 : u ∉ ((aps12_1.flatMap (·.2)).flatMap Bound.defs).map Prod.fst := by
          rwa [← defs_list_eq_of_map hmap1 hmap12_1]
        have hL1 : ρ1[u]? = ρ[u]? := by
          rw [← hρ1Eq]; apply readBack_not_mem
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Bound.defs, List.map_append, List.map_map,
            Function.comp_def, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hu1, huc⟩
        have hR1 : ρ12[u]? = ρ[u]? := by
          apply readBack_not_mem
          simp only [List.flatMap_append, List.map_append, List.map_map,
            Function.comp_def, List.mem_append, not_or]
          exact ⟨hu1_12, hu2_12⟩
        rw [hL1, hR1]

/-! ## 5. Single-step & call-free segment simulation (`fuseStep_ok`, `fuseSegFuel_ok`, `fuseRuns_ok`) -/

private theorem isPureStore_ne_extern {i : Inst VReg} (h : isPureStore i = true) :
    ∀ id a r, i ≠ .externCall id a r := by
  cases i <;> simp [isPureStore] at h ⊢

private theorem isRegOnlyHoist_ne_extern {i : Inst VReg} (h : isRegOnlyHoist i = true) :
    ∀ id a r, i ≠ .externCall id a r := by
  cases i <;> simp [isRegOnlyHoist] at h ⊢

private theorem canHoistBefore_ne_extern {u d : List VReg} {i : Inst VReg}
    (h : canHoistBefore u d i = true) : ∀ id a r, i ≠ .externCall id a r := by
  cases i <;> simp [canHoistBefore, isSimpleInst] at h ⊢

private theorem scanWindow_spec {parts1 : List (X86.Op × List VReg × List (XArg VReg))}
    {c1Uses c1Defs : List VReg} :
    ∀ {lim : Nat} {inSink : Bool} {hoistRev sinkRev rest : List (Inst VReg)} {m : FuseMatch},
      scanWindow parts1 c1Uses c1Defs lim inSink hoistRev sinkRev rest = some m →
      (inSink = false → sinkRev = []) →
      (∀ i ∈ hoistRev, canHoistBefore c1Uses c1Defs i = true) →
      (∀ s ∈ sinkRev, isPureStore s = true) →
      (∀ j ∈ m.hoist ++ m.sink ++ [.zero m.deadZero, .chain m.parts2] ++ m.after,
        j ∈ hoistRev.reverse ++ sinkRev.reverse ++ rest) ∧
      (∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
        execXmmSeq ρ xmms mem ctx (hoistRev.reverse ++ sinkRev.reverse ++ rest) ext = some (ρ', xmms', mem') →
        ∃ ρ'', execXmmSeq ρ xmms mem ctx
          (m.hoist ++ m.sink ++ [.zero m.deadZero, .chain m.parts2] ++ m.after) ext = some (ρ'', xmms', mem') ∧
          EnvEq [] ρ' ρ'') ∧
      (∀ i ∈ m.hoist, canHoistBefore c1Uses c1Defs i = true) ∧
      (∀ s ∈ m.sink, isPureStore s = true) ∧
      trySplice parts1 m.deadZero m.parts2 = some (m.fused, m.deadCarry) ∧
      regsDisjoint (m.sink.flatMap Inst.uses) (m.deadZero :: m.deadCarry :: m.parts2.flatMap (·.2.1)) = true ∧
      regsDisjoint (m.after.flatMap Inst.uses) [m.deadCarry, m.deadZero] = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [scanWindow] at h
  | _ + 1, _, _, _, [], _, h, _, _, _ => by simp [scanWindow] at h
  | lim + 1, inSink, hoistRev, sinkRev, i :: rest, m, h, hinv, hH, hS => by
      have hstep : (if !inSink && canHoistBefore c1Uses c1Defs i then
          scanWindow parts1 c1Uses c1Defs lim false (i :: hoistRev) sinkRev rest
        else if inSink && isRegOnlyHoist i && canHoistBefore c1Uses c1Defs i &&
                regsDisjoint i.defs (sinkRev.flatMap Inst.uses) then
          scanWindow parts1 c1Uses c1Defs lim true (i :: hoistRev) sinkRev rest
        else if isPureStore i then
          scanWindow parts1 c1Uses c1Defs lim true hoistRev (i :: sinkRev) rest
        else none) = some m →
        (∀ j ∈ m.hoist ++ m.sink ++ [.zero m.deadZero, .chain m.parts2] ++ m.after,
          j ∈ hoistRev.reverse ++ sinkRev.reverse ++ (i :: rest)) ∧
        (∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
          execXmmSeq ρ xmms mem ctx (hoistRev.reverse ++ sinkRev.reverse ++ (i :: rest)) ext = some (ρ', xmms', mem') →
          ∃ ρ'', execXmmSeq ρ xmms mem ctx
            (m.hoist ++ m.sink ++ [.zero m.deadZero, .chain m.parts2] ++ m.after) ext = some (ρ'', xmms', mem') ∧
            EnvEq [] ρ' ρ'') ∧
        (∀ j ∈ m.hoist, canHoistBefore c1Uses c1Defs j = true) ∧
        (∀ s ∈ m.sink, isPureStore s = true) ∧
        trySplice parts1 m.deadZero m.parts2 = some (m.fused, m.deadCarry) ∧
        regsDisjoint (m.sink.flatMap Inst.uses) (m.deadZero :: m.deadCarry :: m.parts2.flatMap (·.2.1)) = true ∧
        regsDisjoint (m.after.flatMap Inst.uses) [m.deadCarry, m.deadZero] = true := by
        intro h'
        split at h'
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hsn : sinkRev = [] := hinv hc.1
          subst hsn
          have ih := scanWindow_spec h' (fun _ => rfl)
            (fun j hj => by rcases List.mem_cons.1 hj with rfl | h1; exact hc.2; exact hH j h1) hS
          simpa [List.reverse_cons, List.append_assoc] using ih
        · split at h'
          · rename_i hroCond
            simp only [Bool.and_eq_true] at hroCond
            obtain ⟨⟨⟨_, hro⟩, hcan⟩, hdisjRev⟩ := hroCond
            have hdisj : regsDisjoint i.defs (sinkRev.reverse.flatMap Inst.uses) = true := by
              have h0 := regsDisjoint_mem hdisjRev
              simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
              intro d hd
              cases hc : (sinkRev.reverse.flatMap Inst.uses).contains d with
              | false => rfl
              | true =>
                obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 hc)
                exact absurd (List.mem_flatMap.2 ⟨s, List.mem_reverse.1 hs, hu⟩) (h0 d hd)
            obtain ⟨hsub, hex, hH', hS', hsp', hds', hda'⟩ := scanWindow_spec h' (fun hf => nomatch hf)
              (fun j hj => by rcases List.mem_cons.1 hj with rfl | h1; exact hcan; exact hH j h1) hS
            refine ⟨fun j hj => ?_, ?_, hH', hS', hsp', hds', hda'⟩
            · have hm := hsub j hj
              simp only [List.reverse_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with ((h1 | rfl) | h2) | h3
              · exact .inl (.inl h1)
              · exact .inr (.inl rfl)
              · exact .inl (.inr h2)
              · exact .inr (.inr h3)
            · intro ρ ρ' xmms xmms' mem mem' ctx ext hx
              have hsplit1 : hoistRev.reverse ++ sinkRev.reverse ++ (i :: rest) =
                  hoistRev.reverse ++ ((sinkRev.reverse ++ [i]) ++ rest) := by simp [List.append_assoc]
              rw [hsplit1] at hx
              obtain ⟨ρ1, xm1, m1, hHoist, hRest1⟩ := execXmmSeq_append_inv hx
              obtain ⟨ρ2, xm2, m2, hSI, hTail⟩ := execXmmSeq_append_inv hRest1
              have hSIne : ∀ j ∈ sinkRev.reverse ++ [i], ∀ id a r, j ≠ .externCall id a r := by
                intro j hj; rcases List.mem_append.1 hj with hj | hj
                · exact isPureStore_ne_extern (hS j (List.mem_reverse.1 hj))
                · simp only [List.mem_singleton] at hj; subst hj; exact isRegOnlyHoist_ne_extern hro
              rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hSIne] at hSI
              obtain ⟨ρ2', hIS, heq1⟩ := commute_sink_regOnly hro (fun s hs => hS s (List.mem_reverse.1 hs)) hdisj hSI
              have hISne : ∀ j ∈ i :: sinkRev.reverse, ∀ id a r, j ≠ .externCall id a r := by
                intro j hj; rcases List.mem_cons.1 hj with rfl | hj
                · exact isRegOnlyHoist_ne_extern hro
                · exact isPureStore_ne_extern (hS j (List.mem_reverse.1 hj))
              rw [execXmmSeq_ext_eq (ext₂ := ext) hISne] at hIS
              obtain ⟨ρ3, hTail', heq2⟩ := execXmmSeq_envEq heq1 (fun _ _ _ _ => by simp) hTail
              have hnew : execXmmSeq ρ xmms mem ctx ((i :: hoistRev).reverse ++ sinkRev.reverse ++ rest) ext =
                  some (ρ3, xmms', mem') := by
                have hsp : (i :: hoistRev).reverse ++ sinkRev.reverse ++ rest =
                    hoistRev.reverse ++ ([i] ++ sinkRev.reverse) ++ rest := by simp [List.reverse_cons, List.append_assoc]
                rw [hsp, List.append_assoc, execXmmSeq_append hHoist]
                change execXmmSeq ρ1 xm1 m1 ctx ((i :: sinkRev.reverse) ++ rest) ext = some (ρ3, xmms', mem')
                rw [execXmmSeq_append hIS]
                exact hTail'
              obtain ⟨ρ'', hfin, heq3⟩ := hex hnew
              exact ⟨ρ'', hfin, heq2.trans heq3⟩
          · split at h'
            · rename_i hst
              have ih := scanWindow_spec h' (fun hf => nomatch hf) hH
                (fun s hs => by rcases List.mem_cons.1 hs with rfl | h1; exact hst; exact hS s h1)
              simpa [List.reverse_cons, List.append_assoc] using ih
            · cases h'
      cases i with
      | zero z =>
        cases rest with
        | cons j rest2 =>
          cases j with
          | chain parts2 =>
            simp only [scanWindow] at h
            cases hsp : trySplice parts1 z parts2 with
            | none => simp [hsp] at h
            | some res =>
              obtain ⟨fused, c⟩ := res
              simp only [hsp] at h
              split at h
              · rename_i hcond
                simp only [Option.some.injEq] at h; subst h
                simp only [Bool.and_eq_true] at hcond
                exact ⟨fun _ hj => by simpa [List.append_assoc] using hj,
                  fun hx => ⟨_, by simpa [List.append_assoc] using hx, EnvEq.refl [] _⟩,
                  fun j hj => hH j (List.mem_reverse.1 hj),
                  fun s hs => hS s (List.mem_reverse.1 hs), hsp, hcond.1, hcond.2⟩
              · cases h
          | _ => exact hstep h
        | nil => exact hstep h
      | _ => exact hstep h

private theorem trySplice_ok_parts {parts1 parts2 fused : List (X86.Op × List VReg × List (XArg VReg))}
    {z c : VReg} (h : trySplice parts1 z parts2 = some (fused, c)) :
    chainSpliceOk parts1 = true ∧ chainSpliceOk parts2 = true := by
  unfold trySplice at h
  cases h1 : splitTrailingSetb parts1 with
  | none => simp [h1] at h
  | some r1 =>
    cases parts2 with
    | nil => simp [h1] at h
    | cons p p2 =>
      rcases p with ⟨o, ds, as⟩
      cases ds with
      | cons _ _ => simp [h1] at h
      | nil =>
        cases as with
        | nil => simp [h1] at h
        | cons a1 as1 =>
          cases a1 with
          | m _ | i _ => simp [h1] at h
          | r z' =>
            cases as1 with
            | nil => simp [h1] at h
            | cons a2 as2 =>
              cases a2 with
              | m _ | i _ => simp [h1] at h
              | r c' =>
                cases as2 with
                | cons _ _ => simp [h1] at h
                | nil =>
                  simp only [h1] at h
                  split at h
                  · cases p2 with
                    | nil => simp at h
                    | cons q0 _ =>
                      simp only at h
                      split at h
                      · rename_i hc
                        simp only [Bool.and_eq_true] at hc
                        exact ⟨hc.1.1.2, hc.1.2⟩
                      · cases h
                  · cases h

private theorem fuseStep_ok :
    ∀ {s s' : List (Inst VReg)} {d : List VReg},
      fuseStep s = some (s', d) →
      (∀ i ∈ s, isCallInst i = false) →
      (∀ i ∈ s', isCallInst i = false) ∧
      ∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
        execXmmSeq ρ xmms mem ctx s ext = some (ρ', xmms', mem') →
        ∃ ρ'', execXmmSeq ρ xmms mem ctx s' ext = some (ρ'', xmms', mem') ∧ EnvEq d ρ' ρ''
  | [], _, _, h, _ => by simp [fuseStep] at h
  | i :: rest, s', d, h, hnc => by
      have hrec : ∀ (ih : (fuseStep rest).map (fun (r', d) => (i :: r', d)) = some (s', d)),
          (∀ j ∈ s', isCallInst j = false) ∧
          ∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
            execXmmSeq ρ xmms mem ctx (i :: rest) ext = some (ρ', xmms', mem') →
            ∃ ρ'', execXmmSeq ρ xmms mem ctx s' ext = some (ρ'', xmms', mem') ∧ EnvEq d ρ' ρ'' := by
        intro ih
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ih
        obtain ⟨⟨r', d'⟩, hr, rfl, rfl⟩ := ih
        obtain ⟨hnc', hexec⟩ := fuseStep_ok hr (fun j hj => hnc j (.tail _ hj))
        refine ⟨fun j hj => by rcases List.mem_cons.1 hj with rfl | h1; exact hnc j (.head _); exact hnc' j h1, ?_⟩
        intro ρ ρ' xmms xmms' mem mem' ctx ext hx
        simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
        obtain ⟨⟨ρ1, xm1, m1⟩, hi1, hrest⟩ := hx
        obtain ⟨ρ'', hrest', heq⟩ := hexec hrest
        exact ⟨ρ'', by simp [execXmmSeq, bind, hi1, hrest'], heq⟩
      cases i with
      | chain parts1 =>
        simp only [fuseStep] at h
        cases hsc : scanWindow parts1 (Inst.uses (.chain parts1)) (Inst.defs (.chain parts1)) scanWindowLimit false [] [] rest with
        | none =>
          rw [hsc] at h; exact hrec h
        | some m =>
          rw [hsc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hrestSub, hrestExec, hH, hS, hspl, hdisjS, hdisjA⟩ := scanWindow_spec hsc (fun _ => rfl) (by simp) (by simp)
          simp only [List.reverse_nil, List.nil_append] at hrestSub hrestExec
          obtain ⟨hok1, hok2⟩ := trySplice_ok_parts hspl
          have hnc' : ∀ j ∈ m.hoist ++ (.chain m.fused :: m.sink) ++ m.after, isCallInst j = false := by
            intro j hj
            simp only [List.mem_append, List.mem_cons] at hj
            rcases hj with (hj | h1) | hj
            · exact hnc j (List.mem_cons_of_mem _ (hrestSub j (by simp [hj])))
            · rcases h1 with rfl | hj
              · rfl
              · exact hnc j (List.mem_cons_of_mem _ (hrestSub j (by simp [hj])))
            · exact hnc j (List.mem_cons_of_mem _ (hrestSub j (by simp [hj])))
          refine ⟨hnc', ?_⟩
          intro ρ ρ' xmms xmms' mem mem' ctx ext hx
          simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
          obtain ⟨⟨ρC, xmC, mC⟩, hC0, hRest0⟩ := hx
          obtain ⟨ρR, hRest1, heqR⟩ := hrestExec hRest0
          have hx' : execXmmSeq ρ xmms mem ctx
              (((.chain parts1 :: m.hoist) ++ (m.sink ++ [.zero m.deadZero, .chain m.parts2])) ++ m.after) ext =
              some (ρR, xmms', mem') := by
            have hsrc : ((.chain parts1 :: m.hoist) ++ (m.sink ++ [.zero m.deadZero, .chain m.parts2])) ++ m.after =
                .chain parts1 :: (m.hoist ++ m.sink ++ [.zero m.deadZero, .chain m.parts2] ++ m.after) := by
              simp [List.append_assoc]
            rw [hsrc]; simp only [execXmmSeq, bind, hC0, Option.bind_some]
            simpa [List.append_assoc] using hRest1
          obtain ⟨ρA, xmA, mA, hPre, hAfter⟩ := execXmmSeq_append_inv hx'
          obtain ⟨ρ1, xm1, m1, hCH, hSZC⟩ := execXmmSeq_append_inv hPre
          have hCHne : ∀ j ∈ (.chain parts1 :: m.hoist), ∀ id a r, j ≠ .externCall id a r := by
            intro j hj; rcases List.mem_cons.1 hj with rfl | hj
            · intro _ _ _ h; cases h
            · exact canHoistBefore_ne_extern (hH j hj)
          have hHCne : ∀ j ∈ (m.hoist ++ [.chain parts1]), ∀ id a r, j ≠ .externCall id a r := by
            intro j hj; rcases List.mem_append.1 hj with hj | hj
            · exact canHoistBefore_ne_extern (hH j hj)
            · simp only [List.mem_singleton] at hj; subst hj; intro _ _ _ h; cases h
          have hSZCne : ∀ j ∈ (m.sink ++ [.zero m.deadZero, .chain m.parts2]), ∀ id a r, j ≠ .externCall id a r := by
            intro j hj; rcases List.mem_append.1 hj with hj | hj
            · exact isPureStore_ne_extern (hS j hj)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> (intro _ _ _ h; cases h)
          have hZCSne : ∀ j ∈ (.zero m.deadZero :: .chain m.parts2 :: m.sink), ∀ id a r, j ≠ .externCall id a r := by
            intro j hj; rcases List.mem_cons.1 hj with rfl | hj
            · intro _ _ _ h; cases h
            · rcases List.mem_cons.1 hj with rfl | hj
              · intro _ _ _ h; cases h
              · exact isPureStore_ne_extern (hS j hj)
          -- Step 1: hoist m.hoist before chain1
          rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hCHne] at hCH
          obtain ⟨ρ1', hHC, heq1⟩ := commute_chain_hoist hok1 hH hCH
          rw [execXmmSeq_ext_eq (ext₂ := ext) hHCne] at hHC
          obtain ⟨ρH, xmH, mH, hHoist, hC1⟩ := execXmmSeq_append_inv hHC
          obtain ⟨ρA1, hSZC1, heq2⟩ := execXmmSeq_envEq heq1 (fun _ _ _ _ => by simp) hSZC
          -- Step 2: sink m.sink after [zero, chain2]
          have hdisjS' : regsDisjoint (m.sink.flatMap Inst.uses) (m.deadZero :: m.parts2.flatMap (·.2.1)) = true := by
            have h0 := regsDisjoint_mem hdisjS
            simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true']
            intro x hx
            cases hc : (m.deadZero :: m.parts2.flatMap (·.2.1)).contains x with
            | false => rfl
            | true =>
              have hm := List.contains_iff_mem.1 hc
              have hnot := h0 x hx
              simp only [List.mem_cons] at hm hnot
              rcases hm with rfl | hm'
              · exact absurd (.inl rfl) hnot
              · exact absurd (.inr (.inr hm')) hnot
          rw [execXmmSeq_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) hSZCne] at hSZC1
          obtain ⟨ρA2, hZCS, heq3⟩ := commute_sink_zero_chain hok2 hS hdisjS' hSZC1
          rw [execXmmSeq_ext_eq (ext₂ := ext) hZCSne] at hZCS
          have hZCS_spl : (.zero m.deadZero :: .chain m.parts2 :: m.sink : List (Inst VReg)) =
              [.zero m.deadZero, .chain m.parts2] ++ m.sink := rfl
          rw [hZCS_spl] at hZCS
          obtain ⟨ρZC, xmZC, mZC, hZC, hSink⟩ := execXmmSeq_append_inv hZCS
          -- Step 3: splice [chain1, zero, chain2] into [fused]
          have hTri : execXmmSeq ρH xmH mH ctx [.chain parts1, .zero m.deadZero, .chain m.parts2] =
              some (ρZC, xmZC, mZC) := by
            have hTrine : ∀ j ∈ ([Inst.chain parts1, Inst.zero m.deadZero, Inst.chain m.parts2] : List (Inst VReg)),
                ∀ id a r, j ≠ Inst.externCall id a r := by
              intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl <;> (intro _ _ _ h; cases h)
            rw [execXmmSeq_ext_eq (ext₂ := ext) hTrine]
            simp only [execXmmSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hC1
            obtain ⟨⟨_, _, _⟩, hc1', rfl, rfl, rfl⟩ := hC1
            simp only [execXmmSeq, bind, hc1', Option.bind_some]; exact hZC
          obtain ⟨ρF, hFused, heqF⟩ := splice_carry_chain hspl hTri
          have hFused' : Inst.execXmm ρH xmH mH ctx (.chain m.fused) ext = some (ρF, xmZC, mZC) := by
            rw [execXmm_ext_eq (ext₂ := ExternSpec.ExternEnv.empty) (fun _ _ _ h => by cases h)]; exact hFused
          -- Step 4: run m.sink on ρF (sink avoids [c, z]!)
          have hSinkAvoid : ∀ s ∈ m.sink, ∀ u ∈ s.uses, u ∉ [m.deadCarry, m.deadZero] := by
            have h0 := regsDisjoint_mem hdisjS
            intro s hs u hu hm
            have hnot := h0 u (List.mem_flatMap.2 ⟨s, hs, hu⟩)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hnot
            rcases hm with rfl | rfl <;> simp at hnot
          obtain ⟨ρS, hSink', heqS⟩ := execXmmSeq_envEq heqF hSinkAvoid hSink
          -- Step 5: run m.after on ρS (after avoids [c, z]!)
          have hAfterAvoid : ∀ j ∈ m.after, ∀ u ∈ j.uses, u ∉ [m.deadCarry, m.deadZero] := by
            have h0 := regsDisjoint_mem hdisjA
            intro j hj u hu
            exact h0 u (List.mem_flatMap.2 ⟨j, hj, hu⟩)
          have heqPre : EnvEq [m.deadCarry, m.deadZero] ρA ρS :=
            ((heq2.trans heq3).mono (by simp)).trans heqS
          obtain ⟨ρ'', hAfter', heqEnd⟩ := execXmmSeq_envEq heqPre hAfterAvoid hAfter
          refine ⟨ρ'', ?_, (heqR.mono (by simp)).trans heqEnd⟩
          rw [execXmmSeq_append (by
            rw [execXmmSeq_append hHoist]
            simp only [execXmmSeq, bind, hFused', Option.bind_some]
            exact hSink')]
          exact hAfter'
      | _ =>
        simp only [fuseStep] at h
        exact hrec h

private theorem fuseSegFuel_ok :
    ∀ (fuel : Nat) {s s' : List (Inst VReg)} {dead : List VReg},
      fuseSegFuel fuel s = (s', dead) →
      (∀ i ∈ s, isCallInst i = false) →
      (∀ i ∈ s', isCallInst i = false) ∧
      ∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
        execXmmSeq ρ xmms mem ctx s ext = some (ρ', xmms', mem') →
        ∃ ρ'', execXmmSeq ρ xmms mem ctx s' ext = some (ρ'', xmms', mem') ∧ EnvEq dead ρ' ρ''
  | 0, s, s', dead, h, hnc => by
      simp only [fuseSegFuel, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hnc, fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩
  | fuel + 1, s, s', dead, h, hnc => by
      simp only [fuseSegFuel] at h
      cases hst : fuseStep s with
      | none =>
        simp only [hst, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hnc, fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩
      | some res =>
        obtain ⟨s1, d1⟩ := res
        simp only [hst] at h
        cases hrec : fuseSegFuel fuel s1 with
        | mk out more =>
          simp only [hrec, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hnc1, h1⟩ := fuseStep_ok hst hnc
          obtain ⟨hnc2, h2⟩ := fuseSegFuel_ok fuel hrec hnc1
          refine ⟨hnc2, fun hx => ?_⟩
          obtain ⟨ρ1, hx1, heq1⟩ := h1 hx
          obtain ⟨ρ2, hx2, heq2⟩ := h2 hx1
          exact ⟨ρ2, hx2, (heq1.mono (fun u hu => List.mem_append_left _ hu)).trans
            (heq2.mono (fun u hu => List.mem_append_right _ hu))⟩

/-- Segment correspondence for one block body partitioned at `.call` instructions. -/
private def SegOk (dead : List VReg) (s t : List (Inst VReg)) : Prop :=
  (∃ g vs rs, s = [.call g vs rs] ∧ t = [.call g vs rs]) ∨
  (s ≠ [] ∧ (∀ i ∈ s, isCallInst i = false) ∧ (∀ i ∈ t, isCallInst i = false) ∧
    ∀ {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ext : ExternSpec.ExternEnv},
      execXmmSeq ρ xmms mem ctx s ext = some (ρ', xmms', mem') →
      ∃ ρ'', execXmmSeq ρ xmms mem ctx t ext = some (ρ'', xmms', mem') ∧ EnvEq dead ρ' ρ'')

private theorem SegOk.mono {D₁ D₂ : List VReg} (hsub : ∀ u ∈ D₁, u ∈ D₂) {s t : List (Inst VReg)}
    (h : SegOk D₁ s t) : SegOk D₂ s t := by
  rcases h with hcall | ⟨hne, hns, hnt, hex⟩
  · exact .inl hcall
  · exact .inr ⟨hne, hns, hnt, fun hx => by
      obtain ⟨ρ'', hx', heq⟩ := hex hx
      exact ⟨ρ'', hx', heq.mono hsub⟩⟩

private theorem fuseRuns_spec :
    ∀ (accRev is : List (Inst VReg)),
      (∀ i ∈ accRev, isCallInst i = false) →
      let segs := fuseRuns accRev is
      (segs.map Prod.fst).flatten = accRev.reverse ++ is ∧
      ∀ seg ∈ segs, SegOk (segs.flatMap fun s => s.2.2) seg.1 seg.2.1
  | accRev, [], hacc => by
      simp only [fuseRuns]
      split
      · rename_i he
        simp only [List.isEmpty_iff] at he; subst he; simp
      · rename_i hne
        have hneR : accRev.reverse ≠ [] := by
          intro h; have := List.reverse_eq_nil_iff.1 h; simp [this] at hne
        cases hfg : fuseSegFuel accRev.reverse.length accRev.reverse with
        | mk tgt dead =>
          obtain ⟨hnt, hex⟩ := fuseSegFuel_ok _ hfg (fun i hi => hacc i (List.mem_reverse.1 hi))
          simp only [List.map_singleton, List.flatten_singleton, List.append_nil,
            List.mem_singleton, List.flatMap_singleton]
          refine ⟨trivial, fun seg hseg => ?_⟩
          subst hseg
          exact .inr ⟨hneR, fun i hi => hacc i (List.mem_reverse.1 hi), hnt, hex⟩
  | accRev, i :: rest, hacc => by
      simp only [fuseRuns]
      split
      · rename_i hcall
        have hih := fuseRuns_spec [] rest (by simp)
        have hcallEx : ∃ g vs rs, i = .call g vs rs := by
          cases i <;> simp [isCallInst] at hcall; exact ⟨_, _, _, rfl⟩
        obtain ⟨g, vs, rs, rfl⟩ := hcallEx
        split
        · rename_i he
          simp only [List.isEmpty_iff] at he; subst he
          simp only [List.nil_append, List.reverse_nil, List.map_cons, List.flatten_cons,
            List.singleton_append]
          refine ⟨by simpa using congrArg (Inst.call g vs rs :: ·) hih.1, fun seg hseg => ?_⟩
          rcases List.mem_cons.1 hseg with rfl | hmem
          · exact .inl ⟨g, vs, rs, rfl, rfl⟩
          · exact (hih.2 seg hmem).mono (fun u hu => by simp [hu])
        · rename_i hne
          have hneR : accRev.reverse ≠ [] := by
            intro h; have := List.reverse_eq_nil_iff.1 h; simp [this] at hne
          cases hfg : fuseSegFuel accRev.reverse.length accRev.reverse with
          | mk tgt dead =>
            obtain ⟨hnt, hex⟩ := fuseSegFuel_ok _ hfg (fun j hj => hacc j (List.mem_reverse.1 hj))
            simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
            refine ⟨by rw [hih.1]; simp, fun seg hseg => ?_⟩
            rcases List.mem_cons.1 hseg with rfl | hrest
            · exact (show SegOk dead _ _ from
                .inr ⟨hneR, fun j hj => hacc j (List.mem_reverse.1 hj), hnt, hex⟩).mono
                (fun u hu => by simp [hu])
            · rcases List.mem_cons.1 hrest with rfl | hmem
              · exact .inl ⟨g, vs, rs, rfl, rfl⟩
              · exact (hih.2 seg hmem).mono (fun u hu => by simp [hu])
      · rename_i hnc
        simp only [Bool.not_eq_true] at hnc
        have hih := fuseRuns_spec (i :: accRev) rest (fun j hj => by
          rcases List.mem_cons.1 hj with rfl | h1; exact hnc; exact hacc j h1)
        simpa [List.reverse_cons, List.append_assoc] using hih

/-! ## 6. Block and program lockstep simulation (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim`) -/

private structure BlockOpt (dead : List VReg) (b b' : Block VReg) where
  params : b'.params = b.params
  term : b'.term = b.term
  segs : List (List (Inst VReg) × List (Inst VReg))
  srcFlat : b.body.toList = (segs.map Prod.fst).flatten
  tgtFlat : b'.body.toList = (segs.map Prod.snd).flatten
  segOk : ∀ p ∈ segs, SegOk dead p.1 p.2
  avoids : b'.avoids dead = true

private theorem blockAvoids_eq (dead : List VReg) (b : Block VReg) :
    blockAvoids dead b = b.avoids dead := rfl

private theorem avoids_body {dead : List VReg} {b : Block VReg} (h : b.avoids dead = true)
    {i : Inst VReg} (hi : i ∈ b.body.toList) : ∀ u ∈ i.uses, u ∉ dead := by
  simp only [Block.avoids, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  intro u hu hd
  have := h.1 i hi u hu
  rw [List.contains_iff_mem.2 hd] at this; cases this

private theorem avoids_term {dead : List VReg} {b : Block VReg} (h : b.avoids dead = true) :
    ∀ u ∈ b.term.uses ++ b.term.edgeUses, u ∉ dead := by
  simp only [Block.avoids, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  intro u hu hd
  have := h.2 u hu
  rw [List.contains_iff_mem.2 hd] at this; cases this

private inductive FuncOpt (f f' : Func VReg) : Prop
  | same (heq : f' = f)
  | opt (dead : List VReg)
      (hparams : f'.params = f.params) (hresults : f'.results = f.results) (hconv : f'.conv = f.conv)
      (hsize : f'.blocks.size = f.blocks.size)
      (hblks : ∀ (l : Nat) (b : Block VReg), f.blocks[l]? = some b →
        ∃ b', f'.blocks[l]? = some b' ∧ Nonempty (BlockOpt dead b b'))

private theorem funcOpt_of_optFunc (f : Func VReg) : FuncOpt f (optFunc f) := by
  unfold optFunc
  split
  · exact .same rfl
  · dsimp only
    split
    · exact .same rfl
    · split
      · rename_i hav
        simp only [List.all_eq_true] at hav
        let pairs := f.blocks.toList.map fun b =>
          let (body', dead) := fuseBody b.body.toList
          ({ b with body := body'.toArray }, dead)
        let dead := pairs.flatMap (·.2)
        refine .opt dead rfl rfl rfl (by simp) ?_
        intro l b hb
        have hlt : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
        have hval : f.blocks[l] = b := (Array.getElem?_eq_some_iff.1 hb).2
        have hget : ((pairs.map Prod.fst).toArray)[l]? = some (pairs[l]'(by simp [pairs, hlt])).1 := by
          rw [Array.getElem?_eq_getElem (by simp [pairs, hlt])]; simp
        refine ⟨(pairs[l]'(by simp [pairs, hlt])).1, hget, ?_⟩
        have hspec := fuseRuns_spec [] b.body.toList (by simp)
        have hpairL : pairs[l]'(by simp [pairs, hlt]) =
            ({ b with body := (fuseBody b.body.toList).1.toArray }, (fuseBody b.body.toList).2) := by
          simp [pairs, hval]
        have hdeadSub : ∀ u ∈ (fuseBody b.body.toList).2, u ∈ dead := fun u hu => by
          refine List.mem_flatMap.2 ⟨pairs[l]'(by simp [pairs, hlt]), List.getElem_mem _, ?_⟩
          rw [hpairL]; exact hu
        have havL : ((pairs[l]'(by simp [pairs, hlt])).1).avoids dead = true :=
          hav _ (List.mem_map_of_mem (List.getElem_mem _))
        rw [hpairL] at havL ⊢
        refine ⟨⟨rfl, rfl, (fuseRuns [] b.body.toList).map fun s => (s.1, s.2.1), ?_, ?_, ?_, havL⟩⟩
        · simpa [List.map_map, Function.comp_def] using hspec.1.symm
        · simp [fuseBody, List.map_map, Function.comp_def]
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨seg, hseg, rfl⟩ := hp
          exact (hspec.2 seg hseg).mono (fun u hu => hdeadSub u (by
            simp only [fuseBody]; exact hu))
      · exact .same rfl

private def off (segs : List (List (Inst VReg))) (k : Nat) : Nat := (segs.take k).flatten.length

private theorem off_succ {segs : List (List (Inst VReg))} {k : Nat} {seg : List (Inst VReg)}
    (h : segs[k]? = some seg) : off segs (k + 1) = off segs k + seg.length := by
  simp only [off]; rw [List.take_add_one, h]; simp

private theorem body_split {segs : List (List (Inst VReg))} {k : Nat} {seg : List (Inst VReg)}
    (h : segs[k]? = some seg) :
    segs.flatten = (segs.take k).flatten ++ seg ++ (segs.drop (k + 1)).flatten := by
  have hspl : segs = segs.take k ++ seg :: segs.drop (k + 1) := by
    have hlt : k < segs.length := (List.getElem?_eq_some_iff.1 h).1
    have he : segs[k] = seg := (List.getElem?_eq_some_iff.1 h).2
    conv => lhs; rw [← List.take_append_drop k segs]
    rw [List.drop_eq_getElem_cons hlt, he]
  have h1 := congrArg List.flatten hspl
  simp only [List.flatten_append, List.flatten_cons] at h1
  rw [h1, List.append_assoc]

private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size) (hnc : isCallInst (blk.body[fr.pos]'hlt) = false) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match Inst.execXmm fr.env xmms mem ctx (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
      | some (ρ, xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : blk.body[fr.pos]'hlt with
  | call g vs rs => rw [hi] at hnc; simp [isCallInst] at hnc
  | _ => rfl

private theorem execXmmSeq_star {q : VProgram} {xf : Func VReg} {xb : Block VReg}
    {fr : Frame} {rest : List Frame} {ctx : Word}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) :
    ∀ (is A B : List (Inst VReg)) (fr₀ : Frame) (xmms₀ xmms' : X86.Xmms)
      (mem₀ mem' : Memory) (σ' : Env),
      fr₀.fn = fr.fn → fr₀.label = fr.label →
      xb.body.toList = A ++ is ++ B →
      (∀ i ∈ is, isCallInst i = false) →
      fr₀.pos = A.length →
      execXmmSeq fr₀.env xmms₀ mem₀ ctx is (ExternSpec.defaultEnv q.externs) = some (σ', xmms', mem') →
      Sem.Star (Xv.step q)
        { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + is.length, env := σ' } :: rest }
  | [], A, _, fr₀, xmms₀, xmms', mem₀, mem', σ', _, _, _, _, hpos, hx => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢; subst hpos; exact .refl _
  | i :: is, A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', hfn, hl, hbody, hnc, hpos, hx => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := hx
      have hlt : fr₀.pos < xb.body.size := by
        have := congrArg List.length hbody
        simp only [Array.length_toList, List.length_append, List.length_cons] at this; omega
      have hget : xb.body[fr₀.pos]'hlt = i := by
        have h1' : xb.body.toList[fr₀.pos]? = some i := by rw [hbody, hpos]; simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
        exact Option.some.inj h1'
      have hnc0 : isCallInst (xb.body[fr₀.pos]'hlt) = false := by rw [hget]; exact hnc i (.head _)
      have hstep : Xv.step q { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } =
          .next { mem := m1, ctx, xmms := xm1, stack := { fr₀ with pos := fr₀.pos + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (by rw [hfn]; exact hf) (by rw [hl]; exact hb) hlt hnc0, hget, h1]
      have htail := execXmmSeq_star (rest := rest) hf hb is (A ++ [i]) B
        { fr₀ with pos := fr₀.pos + 1, env := ρ1 } xm1 xmms' m1 mem' σ' hfn hl
        (by rw [hbody]; simp) (fun j hj => hnc j (.tail _ hj)) (by simp [hpos]) hrest
      have hfrEq : ({ { fr₀ with pos := fr₀.pos + 1, env := ρ1 } with pos := (A ++ [i]).length + is.length, env := σ' } : Frame) =
          { fr₀ with pos := A.length + (i :: is).length, env := σ' } := by simp; omega
      rw [hfrEq] at htail
      exact Sem.Star.free hstep htail

/-- Frame relation: either function unchanged (`fr = fr'`), or inside an optimized
block at a segment boundary `k`, or mid-segment inside a call-free segment `k`
where the source has already executed `j` instructions of `srcSeg` and the target
sits at the start of `tgtSeg` (waiting to run `tgtSeg` once `srcSeg` finishes!). -/
private def FrameRel (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory) (xmms₁ xmms₂ : X86.Xmms)
    (ctx : Word) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  (q.funcs[fr.fn]? = none → fr' = fr) ∧
  ∀ f, q.funcs[fr.fn]? = some f →
    let f' := optFunc f
    (f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂ ∧ xmms₁ = xmms₂)) ∨
    ∃ dead b b', f.blocks[fr.label]? = some b ∧ f'.blocks[fr.label]? = some b' ∧
      (∀ (l : Nat) (bl : Block VReg), f.blocks[l]? = some bl →
        ∃ bl', f'.blocks[l]? = some bl' ∧ Nonempty (BlockOpt dead bl bl')) ∧
      ∃ hbo : BlockOpt dead b b',
        (∃ k ≤ hbo.segs.length,
          fr.pos = off (hbo.segs.map Prod.fst) k ∧
          fr'.pos = off (hbo.segs.map Prod.snd) k ∧
          EnvEq dead fr.env fr'.env ∧
          (isTop = true → mem₁ = mem₂ ∧ xmms₁ = xmms₂)) ∨
        (isTop = true ∧
          ∃ k s t j, hbo.segs[k]? = some (s, t) ∧ 0 < j ∧ j < s.length ∧
            (∀ i ∈ s, isCallInst i = false) ∧ (∀ i ∈ t, isCallInst i = false) ∧
            fr.pos = off (hbo.segs.map Prod.fst) k + j ∧
            fr'.pos = off (hbo.segs.map Prod.snd) k ∧
            ∃ ρ₀, EnvEq dead ρ₀ fr'.env ∧
              execXmmSeq ρ₀ xmms₂ mem₂ ctx (s.take j) (ExternSpec.defaultEnv q.externs) = some (fr.env, xmms₁, mem₁) ∧
              ∀ {ρEnd : Env} {xmEnd : X86.Xmms} {mEnd : Memory},
                execXmmSeq ρ₀ xmms₂ mem₂ ctx s (ExternSpec.defaultEnv q.externs) = some (ρEnd, xmEnd, mEnd) →
                ∃ ρT, execXmmSeq ρ₀ xmms₂ mem₂ ctx t (ExternSpec.defaultEnv q.externs) = some (ρT, xmEnd, mEnd) ∧ EnvEq dead ρEnd ρT)

private def StateRel (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₁.ctx = s₂.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => s₁.mem = s₂.mem ∧ s₁.xmms = s₂.xmms
  | fr :: rest₁, fr' :: rest₂ =>
      FrameRel q true s₁.mem s₂.mem s₁.xmms s₂.xmms s₁.ctx fr fr' ∧
      ListRel (FrameRel q false s₁.mem s₂.mem s₁.xmms s₂.xmms s₁.ctx) rest₁ rest₂
  | _, _ => False

private theorem FrameRel.nonTop_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {x1 x2 x1' x2' : X86.Xmms}
    {ctx : Word} {fr fr' : Frame} (h : FrameRel q false m1 m2 x1 x2 ctx fr fr') :
    FrameRel q false m1' m2' x1' x2' ctx fr fr' := by
  obtain ⟨hfn, hl, hd, hnone, hrest⟩ := h
  refine ⟨hfn, hl, hd, hnone, fun f hf => ?_⟩
  rcases hrest f hf with ⟨hfeq, hfreq, _⟩ | ⟨dead, b, b', hb, hb', hall, hbo, hpos⟩
  · exact .inl ⟨hfeq, hfreq, fun h => nomatch h⟩
  · rcases hpos with ⟨k, hk, hp1, hp2, henv, _⟩ | ⟨ht, _⟩
    · exact .inr ⟨dead, b, b', hb, hb', hall, hbo, .inl ⟨k, hk, hp1, hp2, henv, fun h => nomatch h⟩⟩
    · exact nomatch ht

private theorem ListRel.nonTop_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {x1 x2 x1' x2' : X86.Xmms}
    {ctx : Word} : ∀ {r1 r2 : List Frame},
      ListRel (FrameRel q false m1 m2 x1 x2 ctx) r1 r2 →
      ListRel (FrameRel q false m1' m2' x1' x2' ctx) r1 r2
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h.nonTop_irrel hr.nonTop_irrel

private theorem enter_rel {q : VProgram} {g : FunId} {vals : List Word} {fr : Frame}
    (mem : Memory) (xmms : X86.Xmms) (ctx : Word) (h : Xv.enter q g vals = some fr) :
    Xv.enter (optProgram q) g vals = some fr ∧ FrameRel q true mem mem xmms xmms ctx fr fr := by
  unfold Xv.enter at h ⊢
  cases hfg : q.funcs[g]? with
  | none => simp [hfg] at h
  | some f =>
    have hfg' : (optProgram q).funcs[g]? = some (optFunc f) := by
      have hlt : g < q.funcs.size := (Array.getElem?_eq_some_iff.1 hfg).1
      have hval : q.funcs[g] = f := (Array.getElem?_eq_some_iff.1 hfg).2
      rw [Array.getElem?_eq_getElem (by simp [optProgram, hlt])]
      simp [optProgram, hval]
    rw [hfg] at h; rw [hfg']
    simp only [bind, Option.bind_some] at h ⊢
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ρ, hb, rfl⟩ := h
    cases hfo : funcOpt_of_optFunc f with
    | same hfeq =>
      rw [hfeq]
      refine ⟨by simp [hb], rfl, rfl, rfl, fun _ => rfl, fun f1 hf1 => ?_⟩
      rw [hfg] at hf1; injection hf1 with hf1; subst hf1
      exact .inl ⟨hfeq, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | opt dead hparams _ _ _ hblks =>
      refine ⟨by simp [hparams, hb], rfl, rfl, rfl, fun _ => rfl, fun f1 hf1 => ?_⟩
      rw [hfg] at hf1; injection hf1 with hf1; subst hf1
      cases hb0 : f.blocks[0]? with
      | none =>
        have hsz0 : f.blocks.size = 0 := by
          cases hsz : f.blocks.size with
          | zero => rfl
          | succ n => rw [Array.getElem?_eq_getElem (by omega)] at hb0; cases hb0
        have hnil : f.blocks.toList = [] := by
          cases h : f.blocks.toList with
          | nil => rfl
          | cons _ _ => have := congrArg List.length h; simp [hsz0] at this
        have hfeq : optFunc f = f := by
          unfold optFunc; simp [hasChainCandidate, hnil]
        exact .inl ⟨hfeq, rfl, fun _ => ⟨rfl, rfl⟩⟩
      | some b0 =>
        obtain ⟨b0', hb0', ⟨hbo0⟩⟩ := hblks 0 b0 hb0
        exact .inr ⟨dead, b0, b0', rfl, hb0', hblks, hbo0, .inl ⟨0, Nat.zero_le _, rfl, rfl, EnvEq.refl dead _, fun _ => ⟨rfl, rfl⟩⟩⟩

private theorem takeEdge_rel {q : VProgram} {f : Func VReg} {dead : List VReg}
    {s₁ s₂ s₁' : Xv.State} {fr fr' : Frame} {rest₁ rest₂ : List Frame} {ρ₁ ρ₂ : Env} {e : Xv.Edge VReg} {chg : Bool}
    (hf : q.funcs[fr.fn]? = some f)
    (hblks : ∀ (l : Nat) (bl : Block VReg), f.blocks[l]? = some bl →
      ∃ bl', (optFunc f).blocks[l]? = some bl' ∧ Nonempty (BlockOpt dead bl bl'))
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (henv : EnvEq dead ρ₁ ρ₂)
    (heav : ∀ u ∈ e.args, u ∉ dead)
    (hmem : s₁.mem = s₂.mem) (hxm : s₁.xmms = s₂.xmms) (hctx : s₁.ctx = s₂.ctx)
    (hrest : ListRel (FrameRel q false s₁.mem s₂.mem s₁.xmms s₂.xmms s₁.ctx) rest₁ rest₂)
    (ht : Xv.takeEdge f s₁ fr rest₁ ρ₁ e = .next s₁' chg) :
    ∃ s₂', Xv.takeEdge (optFunc f) s₂ fr' rest₂ ρ₂ e = .next s₂' chg ∧ StateRel q s₁' s₂' := by
  unfold Xv.takeEdge at ht ⊢
  rw [← henv.readAll heav]
  cases hvals : readAll ρ₁ e.args with
  | none => simp [hvals] at ht
  | some vals =>
    cases htb : f.blocks[e.target]? with
    | none => simp [hvals, htb] at ht
    | some tb =>
      obtain ⟨tb', htb', ⟨hbo⟩⟩ := hblks e.target tb htb
      simp only [hvals, htb, htb', hbo.params] at ht ⊢
      cases hbp : Lir.bindParams ρ₁ tb.params vals with
      | none => simp [hbp] at ht
      | some ρ₁' =>
        obtain ⟨ρ₂', hbp', henv'⟩ := henv.bindParams hbp
        simp only [hbp, hbp', Sem.Step.next.injEq] at ht ⊢
        obtain ⟨rfl, rfl⟩ := ht
        refine ⟨{ s₂ with stack := { fr' with label := e.target, pos := 0, env := ρ₂' } :: rest₂ },
          by simp [hl], hctx, ?_, hrest.nonTop_irrel⟩
        refine ⟨hfn, rfl, hd, (fun hno => by rw [hf] at hno; cases hno), fun f1 hf1 => ?_⟩
        rw [hf] at hf1; injection hf1 with hf1; subst hf1
        exact .inr ⟨dead, tb, tb', htb, htb', hblks, hbo,
          .inl ⟨0, Nat.zero_le _, rfl, rfl, henv', fun _ => ⟨hmem, hxm⟩⟩⟩

private theorem execJcc_envEq {D : List VReg} {p : X86.Op} {args : List (XArg VReg)} {defs : List VReg}
    {c : X86.Condition} {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : Memory} {ctx : Word} {b : Bool}
    (henv : EnvEq D ρ₁ ρ₂) (hav : ∀ u ∈ xargsRegs args, u ∉ D)
    (h : execJcc p args defs c ρ₁ mem ctx = some (ρ₁', mem', b)) :
    ∃ ρ₂', execJcc p args defs c ρ₂ mem ctx = some (ρ₂', mem', b) ∧ EnvEq D ρ₁' ρ₂' := by
  unfold execJcc at h ⊢
  cases hbs : bindRow p defs args with
  | none => simp [hbs] at h
  | some bs =>
    simp only [hbs, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨ρ1, m1, fl⟩, heb, b', hb', rfl, rfl, rfl⟩ := h
    obtain ⟨hu, _, _⟩ := bindRow_uses_defs_nomem hbs
    obtain ⟨ρ₂', heb2, hdef, hfr⟩ := execBound_agree_frame (ρ₂ := ρ₂)
      (fun u hu' => henv u (hav u (hu u (by simpa using hu')))) heb
    refine ⟨ρ₂', ⟨(ρ₂', m1, fl), heb2, b', hb', rfl, rfl, rfl⟩, fun u hu' => ?_⟩
    by_cases hm : u ∈ ([(p, bs)].flatMap (·.2)).flatMap Bound.defs
    · exact hdef u hm
    · obtain ⟨h1, h2⟩ := hfr u hm; rw [h1, h2]; exact henv u hu'

private theorem takeEdge_ne_final {f : Func VReg} {s : Xv.State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Xv.Edge VReg} {res : Sem.Step Xv.State (List Word × Memory)}
    (hfin : (∃ v, res = .done v) ∨ (∃ r, res = .fail r) ∨ res = .trap)
    (h : Xv.takeEdge f s fr rest ρ e = res) : False := by
  unfold Xv.takeEdge at h
  cases h1 : readAll ρ e.args with
  | none => rw [h1] at h; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
  | some vals =>
    cases h2 : f.blocks[e.target]? with
    | none => rw [h1, h2] at h; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
    | some tb =>
      rw [h1, h2] at h; dsimp only at h
      cases h3 : Lir.bindParams ρ tb.params vals with
      | none => rw [h3] at h; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
      | some ρ' => rw [h3] at h; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h

private theorem term_step_rel {q : VProgram} {f : Func VReg} {dead : List VReg}
    {b b' : Block VReg} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr fr' : Frame} {rest₁ rest₂ : List Frame}
    (hf : q.funcs[fr.fn]? = some f)
    (hb : f.blocks[fr.label]? = some b) (hb' : (optFunc f).blocks[fr.label]? = some b')
    (hblks : ∀ (l : Nat) (bl : Block VReg), f.blocks[l]? = some bl →
      ∃ bl', (optFunc f).blocks[l]? = some bl' ∧ Nonempty (BlockOpt dead bl bl'))
    (hbo : BlockOpt dead b b')
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hpos1 : ¬ fr.pos < b.body.size) (hpos2 : ¬ fr'.pos < b'.body.size)
    (henv : EnvEq dead fr.env fr'.env)
    (hrest : ListRel (FrameRel q false mem mem xmms xmms ctx) rest₁ rest₂) :
    let s₁ : Xv.State := { mem, ctx, xmms, stack := fr :: rest₁ }
    let s₂ : Xv.State := { mem, ctx, xmms, stack := fr' :: rest₂ }
    (∀ {s₁' chg}, Xv.step q s₁ = .next s₁' chg →
      ∃ s₂', Xv.step (optProgram q) s₂ = .next s₂' chg ∧ StateRel q s₁' s₂') ∧
    (∀ {res : Sem.Step Xv.State (List Word × Memory)},
      (∃ v, res = .done v) ∨ (∃ r, res = .fail r) ∨ res = .trap →
      Xv.step q s₁ = res → Xv.step (optProgram q) s₂ = res) := by
  intro s₁ s₂
  have hfq' : (optProgram q).funcs[fr'.fn]? = some (optFunc f) := by
    rw [hfn]
    have hlt : fr.fn < q.funcs.size := (Array.getElem?_eq_some_iff.1 hf).1
    have hval : q.funcs[fr.fn] = f := (Array.getElem?_eq_some_iff.1 hf).2
    rw [Array.getElem?_eq_getElem (by simp [optProgram, hlt])]
    simp [optProgram, hval]
  have havT := avoids_term hbo.avoids
  rw [hbo.term] at havT
  constructor
  · intro s₁' chg hst
    unfold Xv.step at hst ⊢
    simp only [s₁, s₂, hf, hfq', hb, hl, hb', hpos1, hpos2, ↓reduceDIte, hbo.term] at hst ⊢
    rcases ht : b.term with e | ⟨p, args, defs, c, t, e⟩ | xs | ⟨g, xs⟩ | r | _
    · rw [ht] at hst; dsimp only at hst ⊢
      exact takeEdge_rel hf hblks hfn hl hd henv
        (fun u hu => havT u (by simp [ht, Term.edgeUses, Term.edges, hu])) rfl rfl rfl hrest hst
    · rw [ht] at hst; dsimp only at hst ⊢
      cases hj : execJcc p args defs c fr.env mem ctx with
      | none => rw [hj] at hst; cases hst
      | some res =>
        obtain ⟨ρ₁', mem', br⟩ := res
        obtain ⟨ρ₂', hj', henv'⟩ := execJcc_envEq henv
          (fun u hu => havT u (by simp [ht, Term.uses, hu])) hj
        rw [hj']; rw [hj] at hst
        cases br with
        | true =>
          simp only [↓reduceIte] at hst ⊢
          exact takeEdge_rel hf hblks hfn hl hd henv'
            (fun u hu => havT u (by simp [ht, Term.edgeUses, Term.edges, hu])) rfl rfl rfl hrest.nonTop_irrel hst
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
          exact takeEdge_rel hf hblks hfn hl hd henv'
            (fun u hu => havT u (by simp [ht, Term.edgeUses, Term.edges, hu])) rfl rfl rfl hrest.nonTop_irrel hst
    · rw [ht] at hst; dsimp only at hst ⊢
      rw [← henv.readAll (fun u hu => havT u (by simp [ht, Term.uses, hu]))]
      cases hra : readAll fr.env xs with
      | none => rw [hra] at hst; cases hst
      | some vals =>
        simp only [hra] at hst ⊢
        cases hrest with
        | nil => simp at hst
        | cons htop htail =>
          rename_i caller caller' rest₁' rest₂'
          dsimp only at hst ⊢
          obtain ⟨hcfn, hcl, hcd, hcnone, hcf⟩ := htop
          cases hbp : Lir.bindParams caller.env caller.dsts vals with
          | none => simp [hbp] at hst
          | some ρc =>
            simp only [hbp, Sem.Step.next.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            cases hfc : q.funcs[caller.fn]? with
            | none =>
              have hfreq := hcnone hfc
              rcases hfreq.symm with rfl; rw [hbp]
              exact ⟨_, rfl, rfl, ⟨hcfn, hcl, rfl, (fun _ => rfl), fun f1 hf1 => by rw [hfc] at hf1; cases hf1⟩,
                htail.nonTop_irrel⟩
            | some fc =>
              rcases hcf fc hfc with ⟨hfeq, hfreq, _⟩ | ⟨dC, bC, bC', hbC, hbC', hallC, hboC, hposC⟩
              · rcases hfreq.symm with rfl; rw [hbp]
                exact ⟨_, rfl, rfl, ⟨hcfn, hcl, rfl, (fun _ => rfl), fun f1 hf1 => by
                  rw [hfc] at hf1; injection hf1 with hf1; subst hf1
                  exact .inl ⟨hfeq, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩, htail.nonTop_irrel⟩
              · rcases hposC with ⟨kC, hkC, hp1C, hp2C, henvC, _⟩ | ⟨hfalse, _⟩
                · obtain ⟨ρc', hbp', henvC'⟩ := henvC.bindParams hbp
                  rw [hcd, hbp']
                  exact ⟨_, rfl, rfl, ⟨hcfn, hcl, rfl, (fun hno => by rw [hfc] at hno; cases hno), fun f1 hf1 => by
                    rw [hfc] at hf1; injection hf1 with hf1; subst hf1
                    exact .inr ⟨dC, bC, bC', hbC, hbC', hallC, hboC,
                      .inl ⟨kC, hkC, hp1C, hp2C, henvC', fun _ => ⟨rfl, rfl⟩⟩⟩⟩, htail.nonTop_irrel⟩
                · exact nomatch hfalse
    · rw [ht] at hst; dsimp only at hst ⊢
      rw [← henv.readAll (fun u hu => havT u (by simp [ht, Term.uses, hu]))]
      cases hra : readAll fr.env xs with
      | none => rw [hra] at hst; cases hst
      | some vals =>
        simp only [hra, bind, Option.bind_some] at hst ⊢
        cases hent : Xv.enter q g vals with
        | none => simp [hent] at hst
        | some fr0 =>
          simp only [hent, Sem.Step.next.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨hent', hfr0⟩ := enter_rel mem X86.Xmms.empty ctx hent
          rw [hent']
          exact ⟨_, rfl, rfl, hfr0, hrest.nonTop_irrel⟩
    · rw [ht] at hst; dsimp only at hst ⊢; cases hst
    · rw [ht] at hst; dsimp only at hst ⊢; cases hst
  · intro res hfin hst
    unfold Xv.step at hst ⊢
    simp only [s₁, s₂, hf, hfq', hb, hl, hb', hpos1, hpos2, ↓reduceDIte, hbo.term] at hst ⊢
    rcases ht : b.term with e | ⟨p, args, defs, c, t, e⟩ | xs | ⟨g, xs⟩ | r | _
    · rw [ht] at hst; dsimp only at hst ⊢; exact absurd hst (fun h => takeEdge_ne_final hfin h)
    · rw [ht] at hst; dsimp only at hst ⊢
      cases hj : execJcc p args defs c fr.env mem ctx with
      | none => rw [hj] at hst; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hst
      | some r =>
        rcases r with ⟨ρ1, m1, br⟩; rw [hj] at hst
        exact absurd hst (fun h => takeEdge_ne_final hfin h)
    · rw [ht] at hst; dsimp only at hst ⊢
      rw [← henv.readAll (fun u hu => havT u (by simp [ht, Term.uses, hu]))]
      cases hra : readAll fr.env xs with
      | none => rw [hra] at hst; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hst
      | some vals =>
        simp only [hra] at hst ⊢
        cases hrest with
        | nil => exact hst
        | @cons caller _ _ _ _ _ =>
          dsimp only at hst ⊢
          cases hbp : Lir.bindParams caller.env caller.dsts vals <;> rw [hbp] at hst <;> (rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hst)
    · rw [ht] at hst; dsimp only at hst ⊢
      cases hta : readAll fr.env xs >>= Xv.enter q g <;> rw [hta] at hst <;> (rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hst)
    · rw [ht] at hst; dsimp only at hst ⊢; exact hst
    · rw [ht] at hst; dsimp only at hst ⊢; exact hst

private theorem step_body_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ r, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail r) ∧
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases blk.body[fr.pos]'hlt with
  | call g vs rs =>
    simp only
    cases readAll fr.env vs >>= Xv.enter q g <;> simp
  | op _ _ _ | fused _ _ _ _ _ | chain _ | move _ _ | zero _ | vec16 _ _ _ _ | vec _ | externCall _ _ _ =>
    simp only
    cases Inst.execXmm fr.env xmms mem ctx _ (ExternSpec.defaultEnv q.externs) <;> simp

private theorem flatten_map_singleton {α : Type} (l : List α) : (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem seg_getElem_eq {segs : List (List (Inst VReg))} {k j : Nat} {seg : List (Inst VReg)}
    (hk : segs[k]? = some seg) (hj : j < seg.length) :
    off segs k + j < segs.flatten.length ∧
    segs.flatten[off segs k + j]? = some (seg[j]'hj) := by
  have hsp := body_split hk
  refine ⟨by rw [hsp]; simp [off]; omega, ?_⟩
  rw [hsp]; simp [off, List.getElem?_append, hj]

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s₁ s₂ s₁' : Xv.State} {chg : Bool},
      StateRel q s₁ s₂ → Xv.step q s₁ = .next s₁' chg →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ chg.toNat s₂' ∧ StateRel q s₁' s₂' := by
  intro s₁ s₂ s₁' chg hrel hstep
  obtain ⟨hctx, hst⟩ := hrel
  rcases s₁ with ⟨mem₁, ctx₁, xmms₁, stack₁⟩
  rcases s₂ with ⟨mem₂, ctx₂, xmms₂, stack₂⟩
  simp only at hctx hst
  subst hctx
  cases stack₁ with
  | nil => simp [Xv.step] at hstep
  | cons fr rest₁ =>
    cases stack₂ with
    | nil => exact False.elim hst
    | cons fr' rest₂ =>
      obtain ⟨hfr, hrest⟩ := hst
      obtain ⟨hfn, hl, hd, hnone, htop⟩ := hfr
      cases hfq : q.funcs[fr.fn]? with
      | none => simp [Xv.step, hfq] at hstep
      | some f =>
        have hfq' : (optProgram q).funcs[fr'.fn]? = some (optFunc f) := by
          rw [hfn]
          have hlt : fr.fn < q.funcs.size := (Array.getElem?_eq_some_iff.1 hfq).1
          have hval : q.funcs[fr.fn] = f := (Array.getElem?_eq_some_iff.1 hfq).2
          rw [Array.getElem?_eq_getElem (by simp [optProgram, hlt])]
          simp [optProgram, hval]
        rcases htop f hfq with ⟨hfeq, hfreq, hmx⟩ | ⟨dead, b, b', hb, hb', hblks, hbo, hposCase⟩
        · -- Function unchanged: 1-to-1 identical step!
          obtain ⟨rfl, rfl⟩ := hmx rfl
          rcases hfreq.symm with rfl
          cases hbl : f.blocks[fr.label]? with
          | none => simp [Xv.step, hfq, hbl] at hstep
          | some blk =>
            by_cases hlt : fr.pos < blk.body.size
            · unfold Xv.step at hstep
              simp only [hfq, hbl, hlt, ↓reduceDIte] at hstep
              cases hi : blk.body[fr.pos]'hlt with
              | call g vs rs =>
                rw [hi] at hstep
                cases hra : readAll fr.env vs with
                | none => simp [hra] at hstep
                | some vals =>
                  simp only [hra, bind, Option.bind_some] at hstep
                  cases hent : Xv.enter q g vals with
                  | none => simp [hent] at hstep
                  | some callee =>
                    simp only [hent, Sem.Step.next.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    obtain ⟨hent', hcallee⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ hent
                    have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest₂ } =
                        .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest₂ } true := by
                      unfold Xv.step; simp only [hfq', hfeq, hbl, hlt, ↓reduceDIte, hi, hra, bind, Option.bind_some, hent']
                    refine ⟨_, .charge hst2 (.refl _), rfl, hcallee, .cons ?_ hrest.nonTop_irrel⟩
                    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun f1 hf1 => ?_⟩
                    rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                    exact .inl ⟨hfeq, rfl, fun h => nomatch h⟩
              | _ =>
                rw [hi] at hstep
                cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                | none => rw [hi] at hx; simp [hx] at hstep
                | some res =>
                  obtain ⟨ρ1, xm1, m1⟩ := res
                  rw [hi] at hx
                  simp only [hx, Sem.Step.next.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest₂ } =
                      .next { mem := m1, ctx := ctx₁, xmms := xm1, stack := { fr with pos := fr.pos + 1, env := ρ1 } :: rest₂ } false := by
                    unfold Xv.step; simp only [hfq', hfeq, hbl, hlt, ↓reduceDIte, hi, optProgram_externs, hx]
                  refine ⟨_, .free hst2 (.refl _), rfl, ⟨rfl, rfl, rfl, fun _ => rfl, fun f1 hf1 => ?_⟩, hrest.nonTop_irrel⟩
                  rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                  exact .inl ⟨hfeq, rfl, fun _ => ⟨rfl, rfl⟩⟩
            · -- Terminator in unchanged function
              have hboSelf : BlockOpt [] blk blk :=
                ⟨rfl, rfl, blk.body.toList.map fun i => ([i], [i]),
                  by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                  by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                  fun p hp => by
                    simp only [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
                    cases i with
                    | call g vs rs => exact .inl ⟨g, vs, rs, rfl, rfl⟩
                    | _ => exact .inr ⟨by simp, by simp [isCallInst], by simp [isCallInst], fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩,
                  by simp [Block.avoids]⟩
              have hblksSelf : ∀ (l : Nat) (bl : Block VReg), f.blocks[l]? = some bl →
                  ∃ bl', (optFunc f).blocks[l]? = some bl' ∧ Nonempty (BlockOpt [] bl bl') := fun l bl hbl' => by
                rw [hfeq]; exact ⟨bl, hbl',
                  ⟨⟨rfl, rfl, bl.body.toList.map fun i => ([i], [i]),
                    by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                    by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                    fun p hp => by
                      simp only [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
                      cases i with
                      | call g vs rs => exact .inl ⟨g, vs, rs, rfl, rfl⟩
                      | _ => exact .inr ⟨by simp, by simp [isCallInst], by simp [isCallInst], fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩,
                    by simp [Block.avoids]⟩⟩⟩
              obtain ⟨s₂', hst2, hrel'⟩ := (term_step_rel hfq hbl (by rw [hfeq]; exact hbl) hblksSelf hboSelf
                rfl rfl rfl hlt hlt (EnvEq.refl [] _) hrest).1 hstep
              cases chg
              · exact ⟨s₂', .free hst2 (.refl _), hrel'⟩
              · exact ⟨s₂', .charge hst2 (.refl _), hrel'⟩
        · -- Function optimized!
          rcases hposCase with ⟨k, hk, hpos1, hpos2, henv, hmx⟩ | ⟨_, k, s, t, j, hsegk, hjpos, hjlt, hns, hnt, hpos1, hpos2, ρ₀, henv0, hpref, hsegSim⟩
          · -- At segment boundary `k`
            obtain ⟨rfl, rfl⟩ := hmx rfl
            by_cases hltK : k < hbo.segs.length
            · obtain ⟨⟨s, t⟩, hsegk⟩ : ∃ st, hbo.segs[k]? = some st := ⟨hbo.segs[k]'hltK, List.getElem?_eq_getElem hltK⟩
              have hsk : (hbo.segs.map Prod.fst)[k]? = some s := by rw [List.getElem?_map, hsegk]; rfl
              have htk : (hbo.segs.map Prod.snd)[k]? = some t := by rw [List.getElem?_map, hsegk]; rfl
              have hsegOk := hbo.segOk (s, t) (List.mem_of_getElem? hsegk)
              rcases hsegOk with ⟨g, vs, rs, rfl, rfl⟩ | ⟨hsne, hns, hnt, hsim⟩
              · -- Call segment: `[.call g vs rs]`
                have hlt1 : fr.pos < b.body.size := by
                  have ⟨h1, _⟩ := seg_getElem_eq hsk (j := 0) (by simp)
                  rw [hpos1, ← Array.length_toList, hbo.srcFlat]; omega
                have hget1 : b.body[fr.pos]'hlt1 = .call g vs rs := by
                  have ⟨_, hg⟩ := seg_getElem_eq hsk (j := 0) (by simp)
                  have h1' : b.body.toList[fr.pos]? = some (.call g vs rs) := by
                    rw [hpos1, hbo.srcFlat]; simpa using hg
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt1] at h1'
                  exact Option.some.inj h1'
                have hlt2 : fr'.pos < b'.body.size := by
                  have ⟨h1, _⟩ := seg_getElem_eq htk (j := 0) (by simp)
                  rw [hpos2, ← Array.length_toList, hbo.tgtFlat]; omega
                have hget2 : b'.body[fr'.pos]'hlt2 = .call g vs rs := by
                  have ⟨_, hg⟩ := seg_getElem_eq htk (j := 0) (by simp)
                  have h1' : b'.body.toList[fr'.pos]? = some (.call g vs rs) := by
                    rw [hpos2, hbo.tgtFlat]; simpa using hg
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt2] at h1'
                  exact Option.some.inj h1'
                have havCall : ∀ u ∈ vs, u ∉ dead := by
                  have := avoids_body hbo.avoids (i := .call g vs rs) (hget2 ▸ Array.getElem_mem_toList hlt2)
                  simpa [Inst.uses] using this
                unfold Xv.step at hstep
                simp only [hfq, hb, hlt1, ↓reduceDIte, hget1] at hstep
                cases hra : readAll fr.env vs with
                | none => simp [hra] at hstep
                | some vals =>
                  simp only [hra, bind, Option.bind_some] at hstep
                  cases hent : Xv.enter q g vals with
                  | none => simp [hent] at hstep
                  | some callee =>
                    simp only [hent, Sem.Step.next.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    obtain ⟨hent', hcallee⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ hent
                    have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr' :: rest₂ } =
                        .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rs } :: rest₂ } true := by
                      unfold Xv.step
                      simp only [hfq', hl, hb', hlt2, ↓reduceDIte, hget2, ← henv.readAll havCall,
                        hra, bind, Option.bind_some, hent']
                    refine ⟨_, .charge hst2 (.refl _), rfl, hcallee, .cons ?_ hrest.nonTop_irrel⟩
                    refine ⟨hfn, hl, rfl, (fun hno => by rw [hfq] at hno; cases hno), fun f1 hf1 => ?_⟩
                    rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                    refine .inr ⟨dead, b, b', hb, hb', hblks, hbo, .inl ⟨k + 1, hltK, ?_, ?_, henv, fun h => nomatch h⟩⟩
                    · rw [off_succ hsk, hpos1]; rfl
                    · rw [off_succ htk, hpos2]; rfl
              · -- Call-free segment `s` → `t`: step 0 of `s`!
                cases hsNil : s with
                | nil => exact absurd hsNil hsne
                | cons i0 sRest =>
                  subst hsNil
                  have hlt1 : fr.pos < b.body.size := by
                    have ⟨h1, _⟩ := seg_getElem_eq hsk (j := 0) (by simp)
                    rw [hpos1, ← Array.length_toList, hbo.srcFlat]; omega
                  have hget1 : b.body[fr.pos]'hlt1 = i0 := by
                    have ⟨_, hg⟩ := seg_getElem_eq hsk (j := 0) (by simp)
                    have h1' : b.body.toList[fr.pos]? = some i0 := by
                      rw [hpos1, hbo.srcFlat]; simpa using hg
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt1] at h1'
                    exact Option.some.inj h1'
                  rw [step_noncall_eq hfq hb hlt1 (by rw [hget1]; exact hns i0 (.head _)), hget1] at hstep
                  cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ i0 (ExternSpec.defaultEnv q.externs) with
                  | none => simp [hx] at hstep
                  | some res =>
                    obtain ⟨ρ1, xm1, m1⟩ := res
                    simp only [hx, Sem.Step.next.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    cases sRest with
                    | nil =>
                      -- Single-instruction segment finished immediately: run full `t` on target!
                      have hxS : execXmmSeq fr.env xmms₁ mem₁ ctx₁ [i0] (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1, m1) := by
                        simp [execXmmSeq, bind, hx]
                      obtain ⟨ρT, hT, heqT⟩ := hsim hxS
                      have havT' : ∀ i ∈ t, ∀ u ∈ i.uses, u ∉ dead := by
                        intro i hi u hu
                        refine avoids_body hbo.avoids ?_ u hu
                        rw [hbo.tgtFlat, body_split htk]
                        simp [hi]
                      obtain ⟨ρT', hT', heqT'⟩ := execXmmSeq_envEq henv havT' hT
                      have hstar := execXmmSeq_star (rest := rest₂) hfq' (by rw [hl]; exact hb') t
                        ((hbo.segs.map Prod.snd).take k).flatten ((hbo.segs.map Prod.snd).drop (k + 1)).flatten
                        fr' xmms₁ xm1 mem₁ m1 ρT' rfl rfl (by rw [hbo.tgtFlat]; exact body_split htk) hnt hpos2 hT'
                      refine ⟨_, hstar, rfl, ⟨hfn, hl, hd, (fun hno => by rw [hfq] at hno; cases hno), fun f1 hf1 => ?_⟩, hrest.nonTop_irrel⟩
                      rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                      refine .inr ⟨dead, b, b', hb, hb', hblks, hbo, .inl ⟨k + 1, hltK, ?_, ?_, heqT.trans heqT', fun _ => ⟨rfl, rfl⟩⟩⟩
                      · rw [off_succ hsk, hpos1]; rfl
                      · rw [off_succ htk]; rfl
                    | cons i1 sRest' =>
                      -- Multi-instruction segment: target waits at `off k` (0 steps = `.refl`), enter mid-segment!
                      refine ⟨_, .refl _, rfl, ⟨hfn, hl, hd, (fun hno => by rw [hfq] at hno; cases hno), fun f1 hf1 => ?_⟩, hrest.nonTop_irrel⟩
                      rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                      refine .inr ⟨dead, b, b', hb, hb', hblks, hbo, .inr ⟨rfl, k, i0 :: i1 :: sRest', t, 1, hsegk,
                        Nat.zero_lt_one, by simp, hns, hnt, by simp only; omega, hpos2, fr.env, henv,
                        by simp [execXmmSeq, bind, hx], fun hx' => hsim hx'⟩⟩
            · -- At end of block (`k = hbo.segs.length`): run terminator!
              have hkEq : k = hbo.segs.length := by omega
              subst hkEq
              have hnp1 : ¬ fr.pos < b.body.size := by
                rw [hpos1, ← Array.length_toList, hbo.srcFlat, off, List.take_of_length_le (by simp)]; omega
              have hnp2 : ¬ fr'.pos < b'.body.size := by
                rw [hpos2, ← Array.length_toList, hbo.tgtFlat, off, List.take_of_length_le (by simp)]; omega
              obtain ⟨s₂', hst2, hrel'⟩ := (term_step_rel hfq hb hb' hblks hbo hfn hl hd hnp1 hnp2
                henv hrest).1 hstep
              cases chg
              · exact ⟨s₂', .free hst2 (.refl _), hrel'⟩
              · exact ⟨s₂', .charge hst2 (.refl _), hrel'⟩
          · -- Mid-segment inside call-free segment `k` at offset `j` (`0 < j < s.length`)
            have hsk : (hbo.segs.map Prod.fst)[k]? = some s := by rw [List.getElem?_map, hsegk]; rfl
            have htk : (hbo.segs.map Prod.snd)[k]? = some t := by rw [List.getElem?_map, hsegk]; rfl
            have hlt1 : fr.pos < b.body.size := by
              have ⟨h1, _⟩ := seg_getElem_eq hsk hjlt
              rw [hpos1, ← Array.length_toList, hbo.srcFlat]; omega
            have hget1 : b.body[fr.pos]'hlt1 = s[j]'hjlt := by
              have ⟨_, hg⟩ := seg_getElem_eq hsk hjlt
              have h1' : b.body.toList[fr.pos]? = some (s[j]'hjlt) := by rw [hpos1, hbo.srcFlat]; exact hg
              rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt1] at h1'
              exact Option.some.inj h1'
            rw [step_noncall_eq hfq hb hlt1 (by rw [hget1]; exact hns _ (List.getElem_mem hjlt)), hget1] at hstep
            cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (s[j]'hjlt) (ExternSpec.defaultEnv q.externs) with
            | none => simp [hx] at hstep
            | some res =>
              obtain ⟨ρ1, xm1, m1⟩ := res
              simp only [hx, Sem.Step.next.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              have htakeNext : s.take (j + 1) = s.take j ++ [s[j]'hjlt] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hjlt]; simp
              have hprefNext : execXmmSeq ρ₀ xmms₂ mem₂ ctx₁ (s.take (j + 1)) (ExternSpec.defaultEnv q.externs) = some (ρ1, xm1, m1) := by
                rw [htakeNext, execXmmSeq_append hpref]; simp [execXmmSeq, bind, hx]
              by_cases hjEnd : j + 1 < s.length
              · -- Still mid-segment! Target waits at `off k` (0 steps = `.refl`).
                refine ⟨_, .refl _, rfl, ⟨hfn, hl, hd, (fun hno => by rw [hfq] at hno; cases hno), fun f1 hf1 => ?_⟩, hrest.nonTop_irrel⟩
                rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                refine .inr ⟨dead, b, b', hb, hb', hblks, hbo, .inr ⟨rfl, k, s, t, j + 1, hsegk,
                  Nat.succ_pos j, hjEnd, hns, hnt, by simp only; omega, hpos2, ρ₀, henv0, hprefNext, hsegSim⟩⟩
              · -- Segment `s` just finished (`j + 1 = s.length`): execute full `t` on target!
                have hjEq : j + 1 = s.length := by omega
                rw [hjEq, List.take_length] at hprefNext
                obtain ⟨ρT, hT, heqT⟩ := hsegSim hprefNext
                have havT' : ∀ i ∈ t, ∀ u ∈ i.uses, u ∉ dead := by
                  intro i hi u hu
                  refine avoids_body hbo.avoids ?_ u hu
                  rw [hbo.tgtFlat, body_split htk]; simp [hi]
                obtain ⟨ρT', hT', heqT'⟩ := execXmmSeq_envEq henv0 havT' hT
                have hstar := execXmmSeq_star (rest := rest₂) hfq' (by rw [hl]; exact hb') t
                  ((hbo.segs.map Prod.snd).take k).flatten ((hbo.segs.map Prod.snd).drop (k + 1)).flatten
                  fr' xmms₂ xm1 mem₂ m1 ρT' rfl rfl (by rw [hbo.tgtFlat]; exact body_split htk) hnt hpos2 hT'
                have hklt : k < hbo.segs.length := (List.getElem?_eq_some_iff.1 hsegk).1
                refine ⟨_, hstar, rfl, ⟨hfn, hl, hd, (fun hno => by rw [hfq] at hno; cases hno), fun f1 hf1 => ?_⟩, hrest.nonTop_irrel⟩
                rw [hfq] at hf1; injection hf1 with hf1; subst hf1
                refine .inr ⟨dead, b, b', hb, hb', hblks, hbo, .inl ⟨k + 1, hklt, ?_, ?_, heqT.trans heqT', fun _ => ⟨rfl, rfl⟩⟩⟩
                · rw [off_succ hsk, hpos1]; simp only; omega
                · rw [off_succ htk]; rfl

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s₁ s₂ : Xv.State} {r : Sem.Step Xv.State (List Word × Memory)},
      StateRel q s₁ s₂ → Xv.step q s₁ = r →
      (∃ v, r = .done v) ∨ (∃ res, r = .fail res) ∨ r = .trap →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ 0 s₂' ∧ Xv.step (optProgram q) s₂' = r := by
  intro s₁ s₂ r hrel hstep hfin
  obtain ⟨hctx, hst⟩ := hrel
  rcases s₁ with ⟨mem₁, ctx₁, xmms₁, stack₁⟩
  rcases s₂ with ⟨mem₂, ctx₂, xmms₂, stack₂⟩
  simp only at hctx hst; subst hctx
  cases stack₁ with
  | nil => simp [Xv.step] at hstep; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hstep
  | cons fr rest₁ =>
    cases stack₂ with
    | nil => exact False.elim hst
    | cons fr' rest₂ =>
      obtain ⟨hfr, hrest⟩ := hst
      obtain ⟨hfn, hl, hd, _, htop⟩ := hfr
      cases hfq : q.funcs[fr.fn]? with
      | none => simp [Xv.step, hfq] at hstep; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hstep
      | some f =>
        rcases htop f hfq with ⟨hfeq, hfreq, hmx⟩ | ⟨dead, b, b', hb, hb', hblks, hbo, hposCase⟩
        · obtain ⟨rfl, rfl⟩ := hmx rfl; rcases hfreq.symm with rfl
          cases hbl : f.blocks[fr.label]? with
          | none => simp [Xv.step, hfq, hbl] at hstep; rcases hfin with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hstep
          | some blk =>
            by_cases hlt : fr.pos < blk.body.size
            · have hne := step_body_ne_final (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest₁) hfq hbl hlt
              rcases hfin with ⟨v, rfl⟩ | ⟨res, rfl⟩ | rfl
              · exact absurd hstep (hne.1 v)
              · exact absurd hstep (hne.2.1 res)
              · exact absurd hstep hne.2.2
            · have hboSelf : BlockOpt [] blk blk :=
                ⟨rfl, rfl, blk.body.toList.map fun i => ([i], [i]),
                  by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                  by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                  fun p hp => by
                    simp only [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
                    cases i with
                    | call g vs rs => exact .inl ⟨g, vs, rs, rfl, rfl⟩
                    | _ => exact .inr ⟨by simp, by simp [isCallInst], by simp [isCallInst], fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩,
                  by simp [Block.avoids]⟩
              have hblksSelf : ∀ (l : Nat) (bl : Block VReg), f.blocks[l]? = some bl →
                  ∃ bl', (optFunc f).blocks[l]? = some bl' ∧ Nonempty (BlockOpt [] bl bl') := fun l bl hbl' => by
                rw [hfeq]; exact ⟨bl, hbl',
                  ⟨⟨rfl, rfl, bl.body.toList.map fun i => ([i], [i]),
                    by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                    by simp [List.map_map, Function.comp_def, flatten_map_singleton],
                    fun p hp => by
                      simp only [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
                      cases i with
                      | call g vs rs => exact .inl ⟨g, vs, rs, rfl, rfl⟩
                      | _ => exact .inr ⟨by simp, by simp [isCallInst], by simp [isCallInst], fun hx => ⟨_, hx, EnvEq.refl [] _⟩⟩,
                    by simp [Block.avoids]⟩⟩⟩
              exact ⟨_, .refl _, (term_step_rel hfq hbl (by rw [hfeq]; exact hbl) hblksSelf hboSelf
                rfl rfl rfl hlt hlt (EnvEq.refl [] _) hrest).2 hfin hstep⟩
        · rcases hposCase with ⟨k, hk, hpos1, hpos2, henv, hmx⟩ | ⟨_, k, s, t, j, hsegk, _, hjlt, _, _, hpos1, _, _, _, _, _⟩
          · obtain ⟨rfl, rfl⟩ := hmx rfl
            by_cases hltK : k < hbo.segs.length
            · obtain ⟨⟨s, t⟩, hsegk⟩ : ∃ st, hbo.segs[k]? = some st := ⟨hbo.segs[k]'hltK, List.getElem?_eq_getElem hltK⟩
              have hsk : (hbo.segs.map Prod.fst)[k]? = some s := by rw [List.getElem?_map, hsegk]; rfl
              have hsne : 0 < s.length := by
                rcases hbo.segOk (s, t) (List.mem_of_getElem? hsegk) with ⟨_, _, _, rfl, _⟩ | ⟨hne, _, _, _⟩
                · simp
                · exact List.length_pos_iff.2 hne
              have hlt1 : fr.pos < b.body.size := by
                have ⟨h1, _⟩ := seg_getElem_eq hsk hsne
                rw [hpos1, ← Array.length_toList, hbo.srcFlat]; omega
              have hne := step_body_ne_final (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest₁) hfq hb hlt1
              rcases hfin with ⟨v, rfl⟩ | ⟨res, rfl⟩ | rfl
              · exact absurd hstep (hne.1 v)
              · exact absurd hstep (hne.2.1 res)
              · exact absurd hstep hne.2.2
            · have hkEq : k = hbo.segs.length := by omega
              subst hkEq
              have hnp1 : ¬ fr.pos < b.body.size := by
                rw [hpos1, ← Array.length_toList, hbo.srcFlat, off, List.take_of_length_le (by simp)]; omega
              have hnp2 : ¬ fr'.pos < b'.body.size := by
                rw [hpos2, ← Array.length_toList, hbo.tgtFlat, off, List.take_of_length_le (by simp)]; omega
              exact ⟨_, .refl _, (term_step_rel hfq hb hb' hblks hbo hfn hl hd hnp1 hnp2
                henv hrest).2 hfin hstep⟩
          · have hsk : (hbo.segs.map Prod.fst)[k]? = some s := by rw [List.getElem?_map, hsegk]; rfl
            have hlt1 : fr.pos < b.body.size := by
              have ⟨h1, _⟩ := seg_getElem_eq hsk hjlt
              rw [hpos1, ← Array.length_toList, hbo.srcFlat]; omega
            have hne := step_body_ne_final (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest₁) hfq hb hlt1
            rcases hfin with ⟨v, rfl⟩ | ⟨res, rfl⟩ | rfl
            · exact absurd hstep (hne.1 v)
            · exact absurd hstep (hne.2.1 res)
            · exact absurd hstep hne.2.2

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final hrel hstep hns := by
    cases hstep' : Xv.step q _ with
    | next _ _ => rw [hstep'] at hstep; cases hstep
    | stuck => rw [hstep'] at hstep; cases hstep; exact absurd rfl hns
    | done v =>
      rw [hstep'] at hstep; cases hstep
      obtain ⟨s₂', hstar, hfin⟩ := optProgram_lockstep_final q hrel hstep' (.inl ⟨v, rfl⟩)
      exact ⟨s₂', hstar, hfin ▸ .done⟩
    | fail res =>
      rw [hstep'] at hstep; cases hstep
      obtain ⟨s₂', hstar, hfin⟩ := optProgram_lockstep_final q hrel hstep' (.inr (.inl ⟨res, rfl⟩))
      exact ⟨s₂', hstar, hfin ▸ .fail⟩
    | trap =>
      rw [hstep'] at hstep; cases hstep
      obtain ⟨s₂', hstar, hfin⟩ := optProgram_lockstep_final q hrel hstep' (.inr (.inr rfl))
      exact ⟨s₂', hstar, hfin ▸ .trap⟩

/-! ## 7. Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases funcOpt_of_optFunc f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | opt _ hp hr hc _ _ => exact ⟨hp, hr, hc⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem X86.Xmms.empty ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgram_eval_eq q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk := .inl ((optProgram_eval_eq q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

end IxCC.Xv.Select.Proof.CarryChain

