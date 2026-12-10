import IxCC.Lam.Erase.Proof.Correct
import IxCC.Lam.Erase.Proof.Word

/-! # SrcEval on word arguments

A root may take fixed-width words. The shared run input (`RunInput`: a root index and `Nat`
arguments) does not change: a word parameter's machine argument is its number. SrcEval then
receives, for a word parameter of width `w`, the canonical tower F6w builds for that number
(`Program.mkWord?`), and for a `Nat` parameter the literal, as `CheckedProgram` does.

Erasure unboxes a word tower to the literal of its number (`vr_mkWord`), so the erased program
runs on exactly the arguments it runs on for `Nat` parameters. `erase_refinesW` is
`erase_refines` for this source: everything from Lam down is unchanged.

The towers are built for any number; a number at or above the width's size is not a word of that
width, and the theorems built on this file exclude such inputs by hypothesis. -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId Width)
open IxCC.Sem (Result ClockMono Sim Lang)

/-- A Src program with its checked annotation and, for each root, the declared kind of each
parameter: `none` for `Nat`, `some w` for a word of width `w`. -/
structure CheckedProgramW where
  p : Src.Program
  ch : Src.Relevance.Checked
  params : Nat → List (Option Width)

/-- SrcEval's argument for a machine number at a parameter of kind `t`. -/
def argValW (p : Src.Program) : Option Width → Nat → Src.Value
  | none, m => .lit m
  | some w, m =>
    match p.mkWord? w m with
    | some v => v
    | none => .lit m

/-- SrcEval's arguments for machine numbers at the listed parameter kinds; numbers past the
list are literals. -/
def argValsW (p : Src.Program) : List (Option Width) → List Nat → List Src.Value
  | t :: ts, m :: ms => argValW p t m :: argValsW p ts ms
  | [], ms => ms.map .lit
  | _ :: _, [] => []

/-- Each machine number at a word parameter is below its width's size (the whole 64-bit
argument word, not only its low `w` bits). Numbers past the listed kinds are unconstrained. -/
def ArgsFitW : List (Option Width) → List Nat → Prop
  | some w :: ts, m :: ms => m < w.size ∧ ArgsFitW ts ms
  | none :: ts, _ :: ms => ArgsFitW ts ms
  | _, _ => True

/-- SrcEval from a root on word-or-`Nat` arguments, the value paired with the erasure input. -/
def srcRunW (s : CheckedProgramW) (i : RunInput) (k : Nat) : Result (Input × Src.Value) :=
  match s.p.roots[i.1]? with
  | some (_, c) =>
    (Src.run s.p k c (argValsW s.p (s.params i.1) i.2)).map fun v => (Input.ofProgram s.p s.ch, v)
  | none => .stuck

instance : Lang RunInput CheckedProgramW where
  Val := Input × Src.Value
  run := srcRunW
  mono s i := by
    unfold srcRunW
    split
    · exact ClockMono.map' (Src.run_mono s.p _ _) _
    · exact ClockMono.const _
  obs x := (eraseVal x.1 x.2).bind obsV

/-- Every parameter kind is `Nat`: the arguments are the literals. -/
theorem argValsW_nat (p : Src.Program) : ∀ (ts : List (Option Width)) (ms : List Nat),
    (∀ t ∈ ts, t = none) → argValsW p ts ms = ms.map .lit
  | [], ms, _ => by cases ms <;> rfl
  | t :: ts, [], _ => rfl
  | t :: ts, m :: ms, h => by
    have ht : t = none := h t (List.mem_cons_self ..)
    subst ht
    simp only [argValsW, argValW, List.map_cons, List.cons.injEq, true_and]
    exact argValsW_nat p ts ms fun t' ht' => h t' (List.mem_cons_of_mem _ ht')

/-- With every listed width's tower unboxing, each argument is related to its number's
literal. -/
theorem argValsW_vr {p : Src.Program} {ch : Src.Relevance.Checked}
    {G : Key.GKey → GlobalId → Prop} :
    ∀ (ts : List (Option Width)) (ms : List Nat),
      (∀ w, some w ∈ ts → WordUnboxAt (Input.ofProgram p ch) w) →
      Forall2 (VR (Input.ofProgram p ch) G) (argValsW p ts ms) (ms.map fun n => Val.lit (.nat n))
  | [], ms, _ => by
    induction ms with
    | nil => exact .nil
    | cons n ns ih => exact .cons .lit ih
  | _ :: _, [], _ => .nil
  | t :: ts, m :: ms, hu => by
    refine .cons ?_ (argValsW_vr ts ms fun w hw => hu w (List.mem_cons_of_mem _ hw))
    cases t with
    | none => exact .lit
    | some w =>
      have hw := hu w (List.mem_cons_self ..)
      obtain ⟨⟨c₁, h₁, -⟩, ⟨c₂, h₂, -⟩, ⟨c₃, h₃, -⟩⟩ := hw
      have hk : p.known = (Input.ofProgram p ch).known := rfl
      have h₁' : p.known.wordCtors.lookup w = some c₁ := h₁
      have h₂' : p.known.bitVecOfFin = some c₂ := h₂
      have h₃' : p.known.finMk = some c₃ := h₃
      have hm : p.mkWord? w m = some (.con c₁ [] [] [.con c₂ [] [.val (.lit w.bits)]
          [.con c₃ [] [.val (.lit w.size)] [.lit m, .irr none [] []]]]) := by
        simp [Src.Program.mkWord?, Src.Program.wordCtor?, h₁', h₂', h₃']
      simp only [argValW, hm]
      exact vr_mkWord hk (hu w (List.mem_cons_self ..)) hm

/-- **Erasure refines SrcEval on word arguments**: when every word width a root declares has
an unboxing tower, the erased program's behaviour on every input refines SrcEval's on the
arguments `argValsW` builds, up to equal first-order observations. -/
theorem erase_refinesW {p : Src.Program} {ch : Src.Relevance.Checked} {L : Program}
    {st : Erase.Stats} (h : erase p ch = .ok (L, st)) (params : Nat → List (Option Width))
    (hu : ∀ r w, some w ∈ params r → WordUnboxAt (Input.ofProgram p ch) w) :
    Sem.Refines (⟨p, ch, params⟩ : CheckedProgramW) L := by
  obtain ⟨G, hroots⟩ := erase_correct h
  refine Sem.Refines.of_sim (R := fun x w => x.1 = Input.ofProgram p ch ∧
    VR (Input.ofProgram p ch) G x.2 w) (fun x w ⟨e, hv⟩ => ?_) fun i => ⟨id, ?_⟩
  · show (eraseVal x.1 x.2).bind obsV = obsV w
    rw [e]
    exact vr_obs hv
  · show Sim _ id (srcRunW ⟨p, ch, params⟩ i) (lamRun L i)
    have hlen := hroots.length
    simp only [List.length_map] at hlen
    unfold srcRunW lamRun
    dsimp only
    cases hr : p.roots[i.1]? with
    | none =>
      have : L.roots[i.1]? = none := by
        rw [List.getElem?_eq_none_iff] at hr ⊢
        omega
      rw [this]
      exact Sim.stuck _
    | some ac =>
      obtain ⟨a, c⟩ := ac
      have hc : (p.roots.map (·.2))[i.1]? = some c := by simp [hr]
      obtain ⟨g, hg, hsim⟩ := hroots.get hc
      rw [hg]
      dsimp only
      exact Sim.map_left _ (fun v w hv => ⟨rfl, hv⟩)
        (hsim _ _ (argValsW_vr (params i.1) i.2 (hu i.1)))

end IxCC.Lam.Erase.Proof
