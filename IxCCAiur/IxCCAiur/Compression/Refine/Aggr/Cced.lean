import IxCCAiur.Compression.Refine.Aggr.ChildCheck
import IxCCAiur.Compression.Refine.Aggr.InnerSeg

/-! # The 64-byte `B2M16` pinned child check: `aggr_child_check_env_digest` (`Refine.Aggr.Cced`)

`Aggregation::aggr_child_check_env_digest(kind, key, ixvm_vk_addr, self_vk_addr, …)` loads the
child's system with `aggr_load_sys(kind, ixvm_vk_addr, self_vk_addr)`, runs the child check
`aggr_verify_child(sys, key)` and takes its one claim (`aggr_only_claim`). `cced_good`: the
child check among its calls accepts its child, with the key's 64-byte `B2M16` address equal to
one of `aV`, `aA` (`Good64 R aV aA`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open Refine.Aggr.B2M16 (Addr64 RepAddr64)

/-- A list with one child check, at position `pre.length`, is good when that check is. -/
theorem good_of_split {R : RepIface} {dV dA : SourceValue F} {pre post : List (Call F)}
    {c : Call F} (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ∀ x ∈ post, x.name ≠ avcName)
    (hok : CheckOk R dV dA (pre ++ c :: post) pre.length) : Good R dV dA (pre ++ c :: post) := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hx
    exact absurd hn (hpost x (List.mem_of_getElem? hx))

/-- A list with one child check, at position `pre.length`, is 64-byte good when that check is. -/
theorem good64_of_split {R : RepIface} {aV aA : Addr64} {pre post : List (Call F)}
    {c : Call F} (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ∀ x ∈ post, x.name ≠ avcName)
    (hok : CheckOk64 R aV aA (pre ++ c :: post) pre.length) : Good64 R aV aA (pre ++ c :: post) := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hx
    exact absurd hn (hpost x (List.mem_of_getElem? hx))

theorem lastCall_split {p : Call F → Bool} {pre post : List (Call F)} {c : Call F} :
    lastCall p (pre ++ c :: post) pre.length = pre.reverse.find? p := by
  simp [lastCall, List.take_append_of_le_length (le_refl _)]

theorem nextCall_split {n : String} {pre post : List (Call F)} {c : Call F} :
    nextCall n (pre ++ c :: post) pre.length = post.find? (·.name == n) := by
  unfold nextCall
  rw [show pre ++ c :: post = (pre ++ [c]) ++ post by simp,
    show pre.length + 1 = (pre ++ [c]).length by simp, List.drop_left]

theorem find?_append_some {p : Call F → Bool} {l r : List (Call F)} {c : Call F}
    (h : l.find? p = some c) : (l ++ r).find? p = some c := by
  rw [List.find?_append, h]
  rfl

theorem u64ListList_eq_single {xss : U64ListList} {x : U64List} (h : xss.toL = [x]) :
    xss = .cons x .nil := by
  cases xss with
  | nil => simp [U64ListList.toL] at h
  | cons y ys =>
    simp only [U64ListList.toL, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [U64ListList.toL] at h2

/-- **`Aggregation::aggr_only_claim(claims)`** on claims representing `xss`: `xss` is one
claim. -/
theorem only_claim_ok {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {xss : U64ListList} (ev : ObsFn W "Aggregation::aggr_only_claim" [cv] h r h' cs)
    (hrep : RepU64ListList h xss cv) : (AggregatePure.aggrOnlyClaim xss).ok = 1 := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_only_claim».obs ev with
    ⟨claim, rest, ld1, ld2, -, -, -⟩
  rcases repLinked_load hrep ld1 with ⟨h1, -⟩ | ⟨-, x, xs', a, b, hx, hvs, -, htail⟩
  · simp at h1
  · simp only [List.cons.injEq, and_true] at hvs
    obtain ⟨rfl, rfl⟩ := hvs
    rcases repLinked_load htail ld2 with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rw [u64ListList_eq_single hx]
      rfl
    · simp at h1

/-- **Load, check, take the one claim**: the calls of `aggr_load_sys(kind, dv, da)`, then
`aggr_verify_child(sys, key)` on its result, then `aggr_only_claim` on the claims, followed by
calls without child checks, are 64-byte good for `aV`, `aA`. -/
theorem check_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {kindV keyV dv da sysV vc voc : SourceValue F} {h mls mvc moc : Heap F}
    {csL csV csO rest : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (evL : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h sysV mls csL)
    (evV : ObsFn W "Aggregation::aggr_verify_child" [sysV, keyV] mls vc mvc csV)
    (evO : ObsFn W "Aggregation::aggr_only_claim" [vc] mvc voc moc csO)
    (hbL : FieldArgsBounded csL callBound) (hbV : FieldArgsBounded csV callBound)
    (hrest : InnerSeg rest) :
    Good64 R aV aA (⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: (csL ++
      ⟨"Aggregation::aggr_verify_child", [sysV, keyV], mls⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)))) := by
  obtain ⟨-, cK, kb, hK, hkb, hsys, hrs, hpin, hallL⟩ := load_sys_seg L hdv hda evL hbL
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc, hvb, hinV⟩ :=
    verify_child_seg L evV hbV hsys hrs
  have hone := only_claim_ok evO hcrep
  have hinO : InnerSeg csO := InnerSeg.of_obs evO (by decide +kernel)
  refine good64_of_split (pre := ⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: csL)
    ?_ ?_ ?_
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [avcName]
    · rcases hallL x hx with hl | hl
      · exact (ne_of_leaf hl).1
      · rw [hl]; decide
  · intro x hx
    have hin : InnerSeg (csV ++ ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)) :=
      hinV.append (InnerSeg.cons (by dsimp only; decide +kernel) (hinO.append hrest))
    intro he
    exact avcName_not_inner (he ▸ hin x hx)
  · refine ⟨cK, cC, cB, kb, cb, B, ?_, hkb, ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCore_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, hvb⟩⟩, ?_⟩
    · rw [lastCall_split, List.reverse_cons]
      exact find?_append_some hK
    · rw [nextCall_split]
      exact find?_append_some hC
    · rw [nextCall_split]
      exact find?_append_some hB
    · rcases hpin with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)

/-- **`Aggregation::aggr_child_check_env_digest(kind, key, dv, da, …)`**: its calls are 64-byte
good for `aV`, `aA`. -/
theorem cced_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {kindV keyV dv da vi ai ad r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_child_check_env_digest" [kindV, keyV, dv, da, vi, ai, ad] h r
      h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_check_env_digest».obs ob <;>
    subst_vars <;>
    exact check_good L hdv hda (by assumption) (by assumption) (by assumption)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx]) (by inner_seg)

end Refine.Aggr
