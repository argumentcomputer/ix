import IxCC.Cfg.Rc.WordDefs

/-! # The packed-store check as a proposition

`WordDefs.checkPackedStores` read positively: every array binding of every function passes
`WordDefs.packedStoreOk` (`PackedStoresOk`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.WordDefs

/-- The clause `packedStoreRefusedCode` checks at the binding `x := rhs` of `f`: an array
operation passes `packedStoreOk`; any other right-hand side is unconstrained. -/
def StoreOk (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : Fir.FunId) (x : Fir.Var) :
    Fir.Rhs → Prop
  | .prim (.arr op) as => packedStoreOk F L W f x op as = true
  | _ => True

/-- Every binding of a body of `f` satisfies `StoreOk`, in every join point, arm and default. -/
inductive PackedStoresOk (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : Fir.FunId) :
    Fir.Code → Prop
  | bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code} :
      StoreOk F L W f x rhs → PackedStoresOk F L W f k → PackedStoresOk F L W f (.bind x rhs k)
  | jp {j : Fir.JoinId} {ps : List Fir.Var} {r : Bool} {b k : Fir.Code} :
      PackedStoresOk F L W f b → PackedStoresOk F L W f k → PackedStoresOk F L W f (.jp j ps r b k)
  | case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code} :
      (∀ a ∈ alts, PackedStoresOk F L W f a.body) → (∀ c, d = some c → PackedStoresOk F L W f c) →
      PackedStoresOk F L W f (.case x alts d)
  | jmp {j : Fir.JoinId} {as : List Fir.Arg} : PackedStoresOk F L W f (.jmp j as)
  | ret {a : Fir.Arg} : PackedStoresOk F L W f (.ret a)
  | tcall {g : Fir.FunId} {as : List Fir.Arg} : PackedStoresOk F L W f (.tcall g as)
  | trap : PackedStoresOk F L W f .trap

section
variable {F : Fir.Program} {L : Raw.ArrLayout} {W : WordDefs} {f : Fir.FunId}

private theorem orElse_none {α : Type} {a : Option α} {b : Unit → Option α}
    (h : a.orElse b = none) : a = none ∧ b () = none := by
  cases a <;> simp_all [Option.orElse]

mutual
/-- **The per-body check is sound**: no refused binding means `PackedStoresOk`. -/
theorem packedStoreRefusedCode_sound :
    ∀ c : Fir.Code, packedStoreRefusedCode F L W f c = none → PackedStoresOk F L W f c
  | .bind x rhs k, h => by
    have rest : packedStoreRefusedCode F L W f k = none → StoreOk F L W f x rhs →
        PackedStoresOk F L W f (.bind x rhs k) :=
      fun hk hs => .bind hs (packedStoreRefusedCode_sound k hk)
    cases rhs with
    | prim op as =>
      cases op with
      | arr op =>
        simp only [packedStoreRefusedCode] at h
        split at h
        · next hok => exact rest h hok
        · cases h
      | _ => simp only [packedStoreRefusedCode] at h; exact rest h trivial
    | _ => simp only [packedStoreRefusedCode] at h; exact rest h trivial
  | .jp j ps r b k, h => by
    simp only [packedStoreRefusedCode] at h
    obtain ⟨hb, hk⟩ := orElse_none h
    exact .jp (packedStoreRefusedCode_sound b hb) (packedStoreRefusedCode_sound k hk)
  | .case x alts d, h => by
    simp only [packedStoreRefusedCode] at h
    obtain ⟨ha, hd⟩ := orElse_none h
    exact .case (packedStoreRefusedAlts_sound alts ha) (packedStoreRefusedOpt_sound d hd)
  | .jmp .., _ => .jmp
  | .ret _, _ => .ret
  | .tcall .., _ => .tcall
  | .trap, _ => .trap
theorem packedStoreRefusedAlts_sound :
    ∀ alts : List Fir.Alt, packedStoreRefusedAlts F L W f alts = none →
      ∀ a ∈ alts, PackedStoresOk F L W f a.body
  | [], _ => by simp
  | .mk key b :: rest, h => by
    simp only [packedStoreRefusedAlts] at h
    obtain ⟨hb, hr⟩ := orElse_none h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact packedStoreRefusedCode_sound b hb
    · exact packedStoreRefusedAlts_sound rest hr a ha
theorem packedStoreRefusedOpt_sound :
    ∀ d : Option Fir.Code, packedStoreRefusedOpt F L W f d = none →
      ∀ c, d = some c → PackedStoresOk F L W f c
  | none, _ => by simp
  | some c, h => by
    simp only [packedStoreRefusedOpt] at h
    intro c' e
    cases e
    exact packedStoreRefusedCode_sound c h
end

/-- **The packed-store check is sound**: every function of `F` has `PackedStoresOk` bodies. -/
theorem checkPackedStores_sound (h : checkPackedStores F L W = true) :
    ∀ f fd, F.fun? f = some fd → PackedStoresOk F L W f fd.body := by
  intro f fd hf
  have hmem : (f, fd) ∈ F.funs.toList := Src.NatMap.mem_toList hf
  simp only [checkPackedStores, packedStoreRefusal, Option.isNone_iff_eq_none,
    List.findSome?_eq_none_iff] at h
  have := h (f, fd) hmem
  simp only [Option.map_eq_none_iff] at this
  exact packedStoreRefusedCode_sound fd.body this

end

end IxCC.Cfg.Rc.WordDefs
