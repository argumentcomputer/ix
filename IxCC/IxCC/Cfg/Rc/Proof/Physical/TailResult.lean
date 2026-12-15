import IxCC.Cfg.Rc.Proof.Physical.EntryActivation
import IxCC.Cfg.Rc.Proof.Native.HeapHistory
import IxCC.Own.Plain.Proof.Owned.Inversion
import IxCC.Own.Plain.Proof.Owned.Takes
import IxCC.Fir.Proof.Unfold
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Physical.FusedLexical

/-! A tail call over the typing context: the checker took the arguments' tokens and found none
left (`closed`), so the arguments' values are exactly the path's roots and every token goes to the
callee. No action prefix and no heap change before the jump: a tail call to another function
replaces the frame (`entry_activation`), a tail call to the function itself re-enters block zero
(`self_entry_activation`). The callee runs at a strictly smaller source clock. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Native IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Rt.Rc.Procs IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

theorem source_call_arity {F : Fir.Program} {f : Nat} {args : List Fir.Arg}
    (signature : (Own.Plain.signatures F).lookup f = some args.length)
    {callee : Fir.Fun} (lookup : F.fun? f = some callee)
    {env : Fir.Env} {logical : List Fir.Val} (arguments : Fir.evalArgs env args = some logical) :
    logical.length = callee.params.length := by
  obtain ⟨actual, _, actualLookup, arity⟩ := Own.Plain.signatures_lookup signature
  have same : actual = callee := Option.some.inj (actualLookup.symm.trans lookup)
  subst actual
  exact (Fir.evalArgs_length env arguments).trans arity.symm

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs}

private theorem tail_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → (∃ a, a ∈ args ∧ Own.evalArg ρo a = some v)
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := tail_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

end

end IxCC.Cfg.Rc.Native.Spec
