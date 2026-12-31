import IxCCAiur.Compression.Refine.Aggr.FixedTraversal

/-! # Rooted 19-shape fixed extraction: the summary covers the tree under the root

`FixedTraversal.extract_tree` concludes

  `∃ sum, (∀ cs ∈ sum.traces, …) ∧ (Collision64 sum.hashed ∨ TreeSummaryValid … sum)`.

Nothing in that conclusion ties `sum` to the root `(n, od)` of the `TreeClosed` hypothesis: the empty
summary `⟨[], [], [], [], []⟩` satisfies it with no hypothesis at all.

This file states and proves the rooted form beside it. `TreeCovered read vkA blob sum d n od` is
`TreeClosed` with every child slot additionally required to be recorded in `sum`:

* the node's own call trace is in `sum.traces`;
* a leaf slot `(false, cd)` has a leaf node recorded as `(cd, leafNode) ∈ sum.leaves`;
* a recursive slot `(true, cd)` has a child node `c ∈ sum.recNodes` bound to `cd`
  (`BoundClaim idxA c (b2m16KeyDigest blob) cd`, `c.1 = vkA`) that is itself covered at depth `d - 1`;
* a Shape-12 range root has its assembled leaf recorded as `(od, leafNode) ∈ sum.leaves`;
* a Shape-17 node has `od ∈ sum.externals`.

`extract_tree_rooted` then concludes: the root's trace is in `sum.traces`, and either
`Collision64 sum.hashed` or `TreeSummaryValid … sum ∧ TreeCovered … sum d n od`. The empty summary does
not satisfy it (`not_treeCovered_of_traces_nil`).

Scope. Inside a Shape-12 range subtree (shapes `10` and `11`) the interior nodes are not covered one
by one: the coverage statement for a range root is its assembled whole-batch leaf, which is what
`FixedTraversal.rangeRoot_collapse` yields. No existing declaration is changed.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedTraversalRooted

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.Aggr.Recursion (ByteNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open FixedAllowed (params)
open Refine.Range (Collision64)
open Refine.Aggr.B2M16 (RepAddr64 allowedV64 allowedA64 b2m16KeyDigest assertSameContextBase64)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

/-! ## Coverage predicates -/

/-- The per-shape branch of `FixedTraversal.TreeClosed`, with the condition on a child slot
(`Slot recursive cd`), on a Shape-12 range root (`Range12 od`) and on a Shape-17 external link
(`Ext17 od`) as parameters. With `Slot := SlotClosed …`, `Range12 :=` the range closure and
`Ext17 := fun _ => True` it is the branch of `TreeClosed`. -/
def ShapeBranch (s : Source F) (Slot : Bool → Digest32Words → Prop)
    (Range12 Ext17 : Digest32Words → Prop) (shape : Nat) (od : Digest32Words) : Prop :=
  match shape with
  | 0 => Slot false od
  | 1 => Slot true od
  | 2 | 6 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot false (b2m16KeyDigest l) ∧ Slot false (b2m16KeyDigest r) ∧
      (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
      (FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
  | 3 | 7 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot false (b2m16KeyDigest l) ∧ Slot true (b2m16KeyDigest r) ∧
      (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
      (FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
  | 4 | 8 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot true (b2m16KeyDigest l) ∧ Slot false (b2m16KeyDigest r) ∧
      (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
      (FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
  | 5 | 9 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot true (b2m16KeyDigest l) ∧ Slot true (b2m16KeyDigest r) ∧
      (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
      (FixedPair.context o).ok = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
      assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1
  | 12 => Range12 od
  | 13 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot false (b2m16KeyDigest l) ∧ Slot false (b2m16KeyDigest r)
  | 14 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot true (b2m16KeyDigest l) ∧ Slot false (b2m16KeyDigest r)
  | 15 | 16 =>
    ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
      Slot true (b2m16KeyDigest l) ∧ Slot true (b2m16KeyDigest r)
  | 17 =>
    ∃ (o : List UInt8) (sys claim : SourceValue F) (m' n' : Heap F) (ext : List (Call F)),
      od = b2m16KeyDigest o ∧
      ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m' claim n' ext ∧
      ∃ (u v : Heap F) (b vk entry ins outs opt : SourceValue F) (cs' : List (Call F)),
        MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
        ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
          (.tuple [vk, entry, ins, outs, opt]) v cs' ∧
        Ext17 od ∧
        (opt = .construct "Aggregation::AggrOptBridge" "NoBridge" [] ∨
          ((∃ spec binding target codec cert,
            opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
              [spec, binding, target, codec, cert]) ∧
            ∃ (kind : Bool) (bytes : List UInt8), Slot kind (b2m16KeyDigest bytes)))
  | 18 =>
    ∃ (lb rb : Bool) (l r o : List UInt8), od = b2m16KeyDigest o ∧
      Slot lb (b2m16KeyDigest l) ∧ Slot rb (b2m16KeyDigest r)
  | _ => False

section Rooted

variable {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
  {kA kV : Key} {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}

/-- One node of the traversal: the observed step at `n` (present in `read`, matching the allowed
digest and the expected output digest, executing some shape `< 19` on a blob with the allowed
digest), with `ShapeBranch` for the node's shape. This is the body of `TreeClosed` at one node. -/
def NodeShape (read : StepMap s kb tbl idxA) (blob : List UInt8)
    (Slot : Bool → Digest32Words → Prop) (Range12 Ext17 : Digest32Words → Prop)
    (n : ByteNode) (od : Digest32Words) : Prop :=
  ∃ step, read n = some step ∧ step.ad = b2m16KeyDigest blob ∧ step.od = od ∧
  ∃ (blob' : List UInt8) (shape : Nat) (vAddr aAddr : SourceValue F)
      (m : Heap F) (calls : List (Call F)),
    blob'.length = 144 ∧ b2m16KeyDigest blob = b2m16KeyDigest blob' ∧
    shape < 19 ∧ calls ⊆ step.cs ∧
    RepAddr64 m (allowedV64 blob') vAddr ∧ RepAddr64 m (allowedA64 blob') aAddr ∧
    ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob' (wordsV od))
      m step.r step.t calls ∧
    (blob' = blob → ShapeBranch s Slot Range12 Ext17 shape od)

/-- A child slot `(recursive, cd)` recorded in `sum`: the public child fact of `SlotClosed`, and
* for a leaf slot, a leaf node recorded under `cd` in `sum.leaves`;
* for a recursive slot, a child node in `sum.recNodes` bound to `cd` under the allowed digest, with
  the pinned aggregation key, that satisfies `RecTarget`. -/
def SlotCovered (kb : ByteArray) (idxA : Nat) (vkA : ByteArray) (blob : List UInt8)
    (sum : TreeSummary s) (RecTarget : ByteNode → Digest32Words → Prop)
    (recursive : Bool) (cd : Digest32Words) : Prop :=
  FixedParent.Child kb (params blob) (b2m16KeyDigest blob) recursive cd ∧
  (recursive = false → ∃ leafNode : ByteNode, (cd, leafNode) ∈ sum.leaves) ∧
  (recursive = true →
    ∃ c : ByteNode, c ∈ sum.recNodes ∧ BoundClaim idxA c (b2m16KeyDigest blob) cd ∧ c.1 = vkA ∧
      RecTarget c cd)

/-- A Shape-12 range root recorded in `sum`: the range result at `od`, and the whole-batch leaf the
range tree assembles recorded under `od` in `sum.leaves`. -/
def RangeRootCovered (kb : ByteArray) (tbl : FlatIxvmTables) (blob : List UInt8)
    (sum : TreeSummary s) (od : Digest32Words) : Prop :=
  FixedRangeExecution.Result kb tbl (params blob) (b2m16KeyDigest blob) od 12 ∧
  ∃ leafNode : ByteNode, (od, leafNode) ∈ sum.leaves

/-- A Shape-17 external link recorded in `sum`. -/
def ExternalCovered (sum : TreeSummary s) (od : Digest32Words) : Prop :=
  od ∈ sum.externals

/-- **`sum` covers the tree of depth at most `d` under `(n, od)`.** `TreeClosed` with every reached
node's trace in `sum.traces` and every child slot recorded in `sum` (`SlotCovered`,
`RangeRootCovered`, `ExternalCovered`), recursively through the recorded recursive children. -/
def TreeCovered (read : StepMap s kb tbl idxA) (vkA : ByteArray) (blob : List UInt8)
    (sum : TreeSummary s) : Nat → ByteNode → Digest32Words → Prop
  | 0, _, _ => False
  | d + 1, n, od =>
    (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
    NodeShape read blob
      (SlotCovered kb idxA vkA blob sum (TreeCovered read vkA blob sum d))
      (RangeRootCovered kb tbl blob sum) (ExternalCovered sum) n od

/-- Inclusion of summaries on the four lists coverage reads. -/
def SumLe (a b : TreeSummary s) : Prop :=
  a.leaves ⊆ b.leaves ∧ a.recNodes ⊆ b.recNodes ∧ a.externals ⊆ b.externals ∧
  a.traces ⊆ b.traces

/-! ## Monotonicity -/

theorem slotCovered_mono {a b : TreeSummary s}
    {Rec Rec' : ByteNode → Digest32Words → Prop} {recB : Bool} {cd : Digest32Words}
    (hle : SumLe a b)
    (h : SlotCovered kb idxA vkA blob a Rec recB cd)
    (hRec : ∀ c od', Rec c od' → Rec' c od') :
    SlotCovered kb idxA vkA blob b Rec' recB cd := by
  obtain ⟨hchild, hleaf, hrec⟩ := h
  refine ⟨hchild, fun hf => ?_, fun ht => ?_⟩
  · obtain ⟨leafNode, hmem⟩ := hleaf hf
    exact ⟨leafNode, hle.1 hmem⟩
  · obtain ⟨c, hmem, hclaim, hk, hr⟩ := hrec ht
    exact ⟨c, hle.2.1 hmem, hclaim, hk, hRec c cd hr⟩

theorem nodeShape_mono {read : StepMap s kb tbl idxA}
    {Slot Slot' : Bool → Digest32Words → Prop} {R R' E E' : Digest32Words → Prop}
    {n : ByteNode} {od : Digest32Words}
    (h : NodeShape read blob Slot R E n od)
    (hS : ∀ b cd, Slot b cd → Slot' b cd) (hR : ∀ x, R x → R' x) (hE : ∀ x, E x → E' x) :
    NodeShape read blob Slot' R' E' n od := by
  obtain ⟨step, hread, had, hod, blob', shape, vAddr, aAddr, m, calls, hlen, hdig, hlt, hsub, hV, hA, hobs, hbranch⟩ := h
  refine ⟨step, hread, had, hod, blob', shape, vAddr, aAddr, m, calls, hlen, hdig, hlt, hsub, hV, hA, hobs,
    fun hEq => ?_⟩
  have hb := hbranch hEq
  have pairCtx : ∀ {lb rb : Bool},
      (∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
        Slot lb (b2m16KeyDigest l) ∧ Slot rb (b2m16KeyDigest r) ∧
        (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
        (FixedPair.context o).ok = 1 ∧
        assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
        assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1) →
      (∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
        Slot' lb (b2m16KeyDigest l) ∧ Slot' rb (b2m16KeyDigest r) ∧
        (FixedPair.context l).ok = 1 ∧ (FixedPair.context r).ok = 1 ∧
        (FixedPair.context o).ok = 1 ∧
        assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context r).ctx = 1 ∧
        assertSameContextBase64 (FixedPair.context l).ctx (FixedPair.context o).ctx = 1) := by
    rintro lb rb ⟨l, r, o, ho, hl, hr, hrest⟩
    exact ⟨l, r, o, ho, hS _ _ hl, hS _ _ hr, hrest⟩
  have pair : ∀ {lb rb : Bool},
      (∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
        Slot lb (b2m16KeyDigest l) ∧ Slot rb (b2m16KeyDigest r)) →
      (∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
        Slot' lb (b2m16KeyDigest l) ∧ Slot' rb (b2m16KeyDigest r)) := by
    rintro lb rb ⟨l, r, o, ho, hl, hr⟩
    exact ⟨l, r, o, ho, hS _ _ hl, hS _ _ hr⟩
  interval_cases shape
  · exact hS false od hb
  · exact hS true od hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact pairCtx hb
  · exact False.elim hb
  · exact False.elim hb
  · exact hR od hb
  · exact pair hb
  · exact pair hb
  · exact pair hb
  · exact pair hb
  · obtain ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
      hstr, hparse, hext, hbridge⟩ := hb
    exact ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
      hstr, hparse, hE od hext,
      hbridge.imp id (fun hsb => ⟨hsb.1, hsb.2.elim fun kind hk =>
        hk.elim fun bytes hslot => ⟨kind, bytes, hS _ _ hslot⟩⟩)⟩
  · obtain ⟨lb, rb, l, r, o, ho, hl, hr⟩ := hb
    exact ⟨lb, rb, l, r, o, ho, hS _ _ hl, hS _ _ hr⟩

/-- Coverage is monotone in the summary. -/
theorem treeCovered_mono {read : StepMap s kb tbl idxA} {a b : TreeSummary s}
    (hle : SumLe a b) : ∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
    TreeCovered (kb := kb) read vkA blob a d n od →
    TreeCovered (kb := kb) read vkA blob b d n od := by
  intro d
  induction d with
  | zero => intro n od h; exact False.elim h
  | succ d ih =>
    intro n od h
    obtain ⟨⟨step, hread, hmem⟩, hshape⟩ := h
    refine ⟨⟨step, hread, hle.2.2.2 hmem⟩, nodeShape_mono hshape ?_ ?_ ?_⟩
    · intro recB cd hs
      exact slotCovered_mono hle hs (fun _ _ hr => ih hr)
    · rintro x ⟨hres, leafNode, hm⟩
      exact ⟨hres, leafNode, hle.1 hm⟩
    · intro x he
      exact hle.2.2.1 he

/-! ## Negative control and consequences -/

/-- A summary with no trace covers nothing. In particular the empty summary, which satisfies the
conclusion of `FixedTraversal.extract_tree`, does not satisfy `TreeCovered` at any node. -/
theorem not_treeCovered_of_traces_nil {read : StepMap s kb tbl idxA} {sum : TreeSummary s}
    (hnil : sum.traces = []) (d : Nat) (n : ByteNode) (od : Digest32Words) :
    ¬ TreeCovered (kb := kb) read vkA blob sum d n od := by
  intro h
  cases d with
  | zero => exact h
  | succ d =>
    obtain ⟨⟨step, _, hmem⟩, _⟩ := h
    rw [hnil] at hmem
    cases hmem

/-- A covered node's step is observed in `read` and its trace is recorded. -/
theorem treeCovered_trace {read : StepMap s kb tbl idxA} {sum : TreeSummary s}
    {d : Nat} {n : ByteNode} {od : Digest32Words}
    (h : TreeCovered (kb := kb) read vkA blob sum d n od) :
    ∃ step, read n = some step ∧ step.od = od ∧ step.cs ∈ sum.traces := by
  cases d with
  | zero => exact False.elim h
  | succ d =>
    obtain ⟨⟨step, hread, hmem⟩, step', hread', _, hod, _⟩ := h
    have hEq : step = step' := Option.some.inj (hread.symm.trans hread')
    subst hEq
    exact ⟨step, hread, hod, hmem⟩

/-- A covered leaf slot of a valid summary has its verifier gates. -/
theorem slotCovered_leaf_gates {sum : TreeSummary s}
    {Rec : ByteNode → Digest32Words → Prop} {cd : Digest32Words}
    (hv : TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)
    (h : SlotCovered kb idxA vkA blob sum Rec false cd) :
    ∃ leafNode : ByteNode, LeafChildGates kA kV idxV kb cd leafNode := by
  obtain ⟨leafNode, hmem⟩ := h.2.1 rfl
  exact ⟨leafNode, hv.1 (cd, leafNode) hmem⟩

/-- A covered recursive slot of a valid summary has a child node bound to the slot's digest that
passes the recursive verifier gates and satisfies the recursion target. -/
theorem slotCovered_rec_gates {sum : TreeSummary s}
    {Rec : ByteNode → Digest32Words → Prop} {cd : Digest32Words}
    (hv : TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)
    (h : SlotCovered kb idxA vkA blob sum Rec true cd) :
    ∃ c : ByteNode, BoundClaim idxA c (b2m16KeyDigest blob) cd ∧ c.1 = vkA ∧
      (∃ od', RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) od' c) ∧ Rec c cd := by
  obtain ⟨c, hmem, hclaim, hk, hr⟩ := h.2.2 rfl
  exact ⟨c, hclaim, hk, hv.2.1 c hmem, hr⟩

/-! ## Rooted extraction -/

private theorem collision_mono' {xs ys : List ByteList} (hsub : xs ⊆ ys)
    (hc : Collision64 xs) : Collision64 ys := by
  obtain ⟨a, ha, b, hb, hne, hhash⟩ := hc
  exact ⟨a, hsub ha, b, hsub hb, hne, hhash⟩

/-- `a` with one more trace. -/
private def withTrace (extra : List (Call F)) (a : TreeSummary s) : TreeSummary s :=
  { a with traces := extra :: a.traces }

/-- `a` with one more recursive child. -/
private def withRec (c : ByteNode) (a : TreeSummary s) : TreeSummary s :=
  { a with recNodes := c :: a.recNodes }

/-- `a` with one more external digest and one more trace. -/
private def withExternalTrace (ex : Digest32Words) (extra : List (Call F)) (a : TreeSummary s) :
    TreeSummary s :=
  { a with externals := ex :: a.externals, traces := extra :: a.traces }

/-- The union of two summaries with one more trace. -/
private def joinSummaries (extra : List (Call F)) (a b : TreeSummary s) : TreeSummary s where
  hashed := a.hashed ++ b.hashed
  leaves := a.leaves ++ b.leaves
  recNodes := a.recNodes ++ b.recNodes
  externals := a.externals ++ b.externals
  traces := extra :: (a.traces ++ b.traces)

private theorem sumLe_withTrace (extra : List (Call F)) (a : TreeSummary s) :
    SumLe a (withTrace extra a) :=
  ⟨fun _ hx => hx, fun _ hx => hx, fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx⟩

private theorem sumLe_withRec (c : ByteNode) (a : TreeSummary s) : SumLe a (withRec c a) :=
  ⟨fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx, fun _ hx => hx, fun _ hx => hx⟩

private theorem sumLe_withExternalTrace (ex : Digest32Words) (extra : List (Call F))
    (a : TreeSummary s) : SumLe a (withExternalTrace ex extra a) :=
  ⟨fun _ hx => hx, fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx,
    fun _ hx => List.mem_cons_of_mem _ hx⟩

private theorem sumLe_join_left (extra : List (Call F)) (a b : TreeSummary s) :
    SumLe a (joinSummaries extra a b) :=
  ⟨fun _ hx => List.mem_append_left _ hx, fun _ hx => List.mem_append_left _ hx,
    fun _ hx => List.mem_append_left _ hx,
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩

private theorem sumLe_join_right (extra : List (Call F)) (a b : TreeSummary s) :
    SumLe b (joinSummaries extra a b) :=
  ⟨fun _ hx => List.mem_append_right _ hx, fun _ hx => List.mem_append_right _ hx,
    fun _ hx => List.mem_append_right _ hx,
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)⟩

private theorem extract_slot_rooted
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {recB : Bool} {cd : Digest32Words}
    (ih : ∀ {n' od'}, TreeClosed (kb := kb) read vkA blob d n' od' →
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
        (∃ st, read n' = some st ∧ st.cs ∈ sum.traces) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           TreeCovered (kb := kb) read vkA blob sum d n' od')))
    (hslot : SlotClosed kb idxA vkA blob (TreeClosed read vkA blob d) recB cd) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d) recB cd)) := by
  obtain ⟨hchild, hrec⟩ := hslot
  cases recB with
  | false =>
    obtain ⟨_, leafNode, hgates⟩ := of_leaf P.pins P.decV P.rootV_eq P.idxV_eq hchild
    exact ⟨⟨[], [(cd, leafNode)], [], [], []⟩, (fun _ hm => by cases hm),
      .inr ⟨⟨(fun lf hlf => by cases List.mem_singleton.mp hlf; exact hgates),
            (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩,
        hchild, (fun _ => ⟨leafNode, List.mem_singleton.mpr rfl⟩), (fun h => by cases h)⟩⟩
  | true =>
    obtain ⟨cNode, _, hclaim, hbr⟩ :=
      of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
    rcases hbr with hcol | hgates
    · exact ⟨⟨[ofBytes cNode.1.data.toList, ofBytes vkA.data.toList], [], [], [], []⟩,
        (fun _ hm => by cases hm), .inl hcol⟩
    · obtain ⟨sum, htr, _, hres⟩ := ih (hrec rfl cNode hclaim hgates.1)
      rcases hres with hcol | ⟨hv, hcov⟩
      · exact ⟨sum, htr, .inl hcol⟩
      · refine ⟨withRec cNode sum, htr, .inr ⟨⟨hv.1, fun rn hrn => ?_, hv.2.2⟩,
          hchild, (fun h => by cases h),
          fun _ => ⟨cNode, List.mem_cons.mpr (.inl rfl), hclaim, hgates.1,
            treeCovered_mono (sumLe_withRec cNode sum) hcov⟩⟩⟩
        rcases List.mem_cons.mp hrn with rfl | hrn
        · exact ⟨cd, hgates⟩
        · exact hv.2.1 rn hrn

/-- **Rooted 19-shape fixed extraction.**
From `StaticPolicy` and a depth-bounded `TreeClosed` witness on `read` at the root `(n, od)`, recover
a `TreeSummary` whose call traces all come from `read`, that contains the root's own trace, and
such that either there is an explicit B2M16 prefix `Collision64` among `sum.hashed`, or the summary is valid
(`TreeSummaryValid`) **and covers the tree under the root** (`TreeCovered … sum d n od`): every
reached node's trace and every child slot of every reached node is recorded in `sum`.

Unlike `FixedTraversal.extract_tree`, the conclusion is not satisfied by the empty summary
(`not_treeCovered_of_traces_nil`). `extract_tree`'s conclusion follows from this one
(`extract_tree_of_rooted`). -/
theorem extract_tree_rooted
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od)) := by
  induction d generalizing n od with
  | zero => exact False.elim hclosed
  | succ d ih =>
    obtain ⟨step, hread, had, hod, blob', shape, vAddr, aAddr, m, calls, hlen, hdig, hlt, hsub, hV, hA, hobs,
      hbranch⟩ := hclosed
    have hSelf : ∃ m st, read m = some st ∧ st.cs = step.cs := ⟨n, step, hread, rfl⟩
    rcases align_bytes hdig with hcol | hEq
    · exact ⟨⟨[ofBytes blob, ofBytes blob'], [], [], [], [step.cs]⟩,
        (fun cs hcs => by cases List.mem_singleton.mp hcs; exact hSelf),
        ⟨step, hread, List.mem_singleton.mpr rfl⟩, .inl hcol⟩
    · subst blob'
      have hb := hbranch rfl
      -- A covered branch at this node gives a covered node.
      have mk : ∀ (sum : TreeSummary s), step.cs ∈ sum.traces →
          ShapeBranch s
            (SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d))
            (RangeRootCovered kb tbl blob sum) (ExternalCovered sum) shape od →
          TreeCovered (kb := kb) read vkA blob sum (d + 1) n od :=
        fun sum hmem hbr => ⟨⟨step, hread, hmem⟩, step, hread, had, hod, blob, shape, vAddr, aAddr, m, calls,
          hlen, rfl, hlt, hsub, hV, hA, hobs, fun _ => hbr⟩
      -- A node with one child slot.
      have one : ∀ {recB : Bool} {cd : Digest32Words},
          SlotClosed kb idxA vkA blob (TreeClosed (kb := kb) read vkA blob d) recB cd →
          (∀ sum : TreeSummary s,
            SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d)
              recB cd →
            ShapeBranch s
              (SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d))
              (RangeRootCovered kb tbl blob sum) (ExternalCovered sum) shape od) →
          ∃ sum : TreeSummary s,
            (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
            (∃ st, read n = some st ∧ st.cs ∈ sum.traces) ∧
            (Collision64 sum.hashed ∨
              (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
               TreeCovered (kb := kb) read vkA blob sum (d + 1) n od)) := by
        intro recB cd hslot hbr
        obtain ⟨sum0, htr, hres⟩ := extract_slot_rooted P ih hslot
        have hle := sumLe_withTrace step.cs sum0
        refine ⟨withTrace step.cs sum0, fun cs hcs => ?_,
          ⟨step, hread, List.mem_cons.mpr (.inl rfl)⟩, ?_⟩
        · rcases List.mem_cons.mp hcs with rfl | hrest
          · exact hSelf
          · exact htr cs hrest
        · rcases hres with hcol | ⟨hv, hcov⟩
          · exact .inl hcol
          · exact .inr ⟨hv, mk (withTrace step.cs sum0) (List.mem_cons.mpr (.inl rfl))
              (hbr (withTrace step.cs sum0)
                (slotCovered_mono hle hcov (fun _ _ h => treeCovered_mono hle h)))⟩
      -- A node with two child slots.
      have two : ∀ {lb rb : Bool} {cl cr : Digest32Words},
          SlotClosed kb idxA vkA blob (TreeClosed (kb := kb) read vkA blob d) lb cl →
          SlotClosed kb idxA vkA blob (TreeClosed (kb := kb) read vkA blob d) rb cr →
          (∀ sum : TreeSummary s,
            SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d)
              lb cl →
            SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d)
              rb cr →
            ShapeBranch s
              (SlotCovered kb idxA vkA blob sum (TreeCovered (kb := kb) read vkA blob sum d))
              (RangeRootCovered kb tbl blob sum) (ExternalCovered sum) shape od) →
          ∃ sum : TreeSummary s,
            (∀ cs ∈ sum.traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
            (∃ st, read n = some st ∧ st.cs ∈ sum.traces) ∧
            (Collision64 sum.hashed ∨
              (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
               TreeCovered (kb := kb) read vkA blob sum (d + 1) n od)) := by
        intro lb rb cl cr hl hr hbr
        obtain ⟨s1, htr1, hres1⟩ := extract_slot_rooted P ih hl
        obtain ⟨s2, htr2, hres2⟩ := extract_slot_rooted P ih hr
        have hle1 := sumLe_join_left step.cs s1 s2
        have hle2 := sumLe_join_right step.cs s1 s2
        refine ⟨joinSummaries step.cs s1 s2, fun cs hcs => ?_,
          ⟨step, hread, List.mem_cons.mpr (.inl rfl)⟩, ?_⟩
        · rcases List.mem_cons.mp hcs with rfl | hrest
          · exact hSelf
          · rcases List.mem_append.mp hrest with h1 | h2
            · exact htr1 cs h1
            · exact htr2 cs h2
        · rcases hres1 with hc1 | ⟨hv1, hcov1⟩
          · exact .inl (collision_mono' (fun x hx => List.mem_append_left _ hx) hc1)
          rcases hres2 with hc2 | ⟨hv2, hcov2⟩
          · exact .inl (collision_mono' (fun x hx => List.mem_append_right _ hx) hc2)
          refine .inr ⟨⟨fun lf hlf => ?_, fun rn hrn => ?_, fun ex hex => ?_⟩,
            mk (joinSummaries step.cs s1 s2) (List.mem_cons.mpr (.inl rfl))
              (hbr (joinSummaries step.cs s1 s2)
                (slotCovered_mono hle1 hcov1 (fun _ _ h => treeCovered_mono hle1 h))
                (slotCovered_mono hle2 hcov2 (fun _ _ h => treeCovered_mono hle2 h)))⟩
          · rcases List.mem_append.mp hlf with h1 | h2
            · exact hv1.1 lf h1
            · exact hv2.1 lf h2
          · rcases List.mem_append.mp hrn with h1 | h2
            · exact hv1.2.1 rn h1
            · exact hv2.2.1 rn h2
          · rcases List.mem_append.mp hex with h1 | h2
            · exact hv1.2.2 ex h1
            · exact hv2.2.2 ex h2
      interval_cases shape
      · -- Shape 0: wrap leaf
        exact one hb (fun _ h => h)
      · -- Shape 1: wrap recursive
        exact one hb (fun _ h => h)
      · -- Shape 2: pair (leaf, leaf)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 3: pair (leaf, rec)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 4: pair (rec, leaf)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 5: pair (rec, rec)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 6: structural pair (leaf, leaf)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 7: structural pair (leaf, rec)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 8: structural pair (rec, leaf)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 9: structural pair (rec, rec)
        obtain ⟨l, r, o, ho, hl, hr, hctx⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr', hctx⟩)
      · -- Shape 10: bare range leaf rejected at top level
        exact False.elim hb
      · -- Shape 11: bare range join rejected at top level
        exact False.elim hb
      · -- Shape 12: range root collapsed into its assembled leaf
        obtain ⟨hroot, hsubR⟩ := hb
        obtain ⟨hashed, recs, trs, htr, hres⟩ := rangeRoot_collapse P hroot hsubR
        have htrAll : ∀ cs ∈ step.cs :: trs, ∃ m st, read m = some st ∧ st.cs = cs := by
          intro cs hcs
          rcases List.mem_cons.mp hcs with rfl | hrest
          · exact hSelf
          · exact htr cs hrest
        rcases hres with hcol | ⟨⟨leafNode, hleaf⟩, hrecs⟩
        · exact ⟨⟨hashed, [], recs, [], step.cs :: trs⟩, htrAll,
            ⟨step, hread, List.mem_cons.mpr (.inl rfl)⟩, .inl hcol⟩
        · exact ⟨⟨hashed, [(od, leafNode)], recs, [], step.cs :: trs⟩, htrAll,
            ⟨step, hread, List.mem_cons.mpr (.inl rfl)⟩,
            .inr ⟨⟨fun lf hlf => by cases List.mem_singleton.mp hlf; exact hleaf,
                  hrecs, fun _ hm => by cases hm⟩,
              mk ⟨hashed, [(od, leafNode)], recs, [], step.cs :: trs⟩
                (List.mem_cons.mpr (.inl rfl))
                ⟨hroot, leafNode, List.mem_singleton.mpr rfl⟩⟩⟩
      · -- Shape 13: discharge (leaf, leaf)
        obtain ⟨l, r, o, ho, hl, hr⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr'⟩)
      · -- Shape 14: discharge (rec, leaf)
        obtain ⟨l, r, o, ho, hl, hr⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr'⟩)
      · -- Shape 15: cross binding (rec, rec)
        obtain ⟨l, r, o, ho, hl, hr⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr'⟩)
      · -- Shape 16: catalog join (rec, rec)
        obtain ⟨l, r, o, ho, hl, hr⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨l, r, o, ho, hl', hr'⟩)
      · -- Shape 17: dynamic link (external verifier + optional bridge)
        obtain ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
          hstr, hparse, hbridge⟩ := hb
        have hext : ExternalCall s od :=
          ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
            hstr, hparse⟩
        rcases hbridge with hno | ⟨hsome, kind, bytes, hslot⟩
        · exact ⟨⟨[], [], [], [od], [step.cs]⟩,
            (fun cs hcs => by cases List.mem_singleton.mp hcs; exact hSelf),
            ⟨step, hread, List.mem_singleton.mpr rfl⟩,
            .inr ⟨⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm),
                  (fun ex hex => by cases List.mem_singleton.mp hex; exact hext)⟩,
              mk ⟨[], [], [], [od], [step.cs]⟩ (List.mem_singleton.mpr rfl)
                ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt, cs',
                  hstr, hparse, List.mem_singleton.mpr rfl, .inl hno⟩⟩⟩
        · obtain ⟨sum0, htr, hres⟩ := extract_slot_rooted P ih hslot
          have hle := sumLe_withExternalTrace od step.cs sum0
          refine ⟨withExternalTrace od step.cs sum0, fun cs hcs => ?_,
            ⟨step, hread, List.mem_cons.mpr (.inl rfl)⟩, ?_⟩
          · rcases List.mem_cons.mp hcs with rfl | hrest
            · exact hSelf
            · exact htr cs hrest
          · rcases hres with hcol | ⟨hv, hcov⟩
            · exact .inl hcol
            · refine .inr ⟨⟨hv.1, hv.2.1, fun ex hex => ?_⟩,
                mk (withExternalTrace od step.cs sum0) (List.mem_cons.mpr (.inl rfl))
                  ⟨o, sys, claim, m', n', ext, ho, hver, u, v, b, vk, entry, ins, outs, opt,
                    cs', hstr, hparse, List.mem_cons.mpr (.inl rfl),
                    .inr ⟨hsome, kind, bytes,
                      slotCovered_mono hle hcov (fun _ _ h => treeCovered_mono hle h)⟩⟩⟩
              rcases List.mem_cons.mp hex with rfl | hex
              · exact hext
              · exact hv.2.2 ex hex
      · -- Shape 18: eval discharge (arbitrary left/right kinds)
        obtain ⟨lb, rb, l, r, o, ho, hl, hr⟩ := hb
        exact two hl hr (fun _ hl' hr' => ⟨lb, rb, l, r, o, ho, hl', hr'⟩)

/-- The conclusion of `FixedTraversal.extract_tree` follows from the rooted one. -/
theorem extract_tree_of_rooted
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (h : ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od))) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum) := by
  obtain ⟨sum, htr, _, hres⟩ := h
  exact ⟨sum, htr, hres.imp id (fun hv => hv.1)⟩

end Rooted

/-- info: 'Refine.Aggr.FixedTraversalRooted.treeCovered_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeCovered_mono

/-- info: 'Refine.Aggr.FixedTraversalRooted.not_treeCovered_of_traces_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_treeCovered_of_traces_nil

/-- info: 'Refine.Aggr.FixedTraversalRooted.extract_tree_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_tree_rooted

end Refine.Aggr.FixedTraversalRooted
