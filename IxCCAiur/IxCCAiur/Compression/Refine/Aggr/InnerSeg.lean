import IxCCAiur.Compression.Refine.Aggr.Inner
import IxCCAiur.Compression.Refine.Aggr.KeyScope

/-! # Call lists without child checks (`Refine.Aggr.InnerSeg`)

`InnerSeg cs`: every call in `cs` is of a function in `innerNames`, so none is a child check.
Lists built from records of inner functions and from the calls of their derivations are inner
(`InnerSeg.nil`, `.cons`, `.append`, `.of_obs`); the tactic `inner_seg` assembles them. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem avcName_not_inner : avcName ∉ innerNames := avc_not_inner

/-- Every call is of a function in `innerNames`. -/
def InnerSeg (cs : List (Call F)) : Prop := ∀ c ∈ cs, c.name ∈ innerNames

theorem InnerSeg.nil : InnerSeg ([] : List (Call F)) := fun _ h => nomatch h

theorem InnerSeg.cons {c : Call F} {cs : List (Call F)} (hc : c.name ∈ innerNames)
    (h : InnerSeg cs) : InnerSeg (c :: cs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hc
  · exact h x hx

theorem InnerSeg.append {l r : List (Call F)} (hl : InnerSeg l) (hr : InnerSeg r) :
    InnerSeg (l ++ r) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hl x hx
  · exact hr x hx

theorem InnerSeg.of_obs {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} (ob : ObsFn W name args h r h' cs)
    (hn : name ∈ innerNames) : InnerSeg cs :=
  obs_calls_mem_of_closed innerNames_closed ob hn

theorem InnerSeg.good {R : RepIface} {dV dA : B2M16.Addr64} {cs : List (Call F)}
    (h : InnerSeg cs) : Good R dV dA cs :=
  Good.of_forall fun c hc he => avcName_not_inner (he ▸ h c hc)

theorem InnerSeg.scoped {R : RepIface} {v a : SourceValue F} {cs : List (Call F)}
    (h : InnerSeg cs) : ScopedGood R v a cs :=
  fun _ _ _ => h.good

/-- Assemble `InnerSeg` of a list of records and derivations' calls. -/
macro "inner_seg" : tactic =>
  `(tactic| repeat (first
    | exact InnerSeg.nil
    | refine InnerSeg.append ?_ ?_
    | refine InnerSeg.cons (by dsimp only; decide +kernel) ?_
    | exact InnerSeg.of_obs (by assumption) (by decide +kernel)))

end Refine.Aggr
