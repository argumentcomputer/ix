import IxCC.Ground.Pipeline
import IxCC.Ground.StrictCheck
import IxCC.Ground.TrapFreeCheck

/-!
# The trap-free array grounding check (`IxCC.Ground.PipelineT`)

`groundShapeCheckSrcAT` is `groundShapeCheckSrcA` with the decisions under which SrcEval never
traps on the root's closure: the strict `let` check on Route M's walk (`strictLetsLB`), an in-range
theorem at every `Array.getInternal` entry (`arrayLtAllB`, at the key the certificate `ltKeys`
gives the entry), and the empty-eliminator shape at every eliminator of an empty kind
(`emptyRecsAllB`, `emptyCasesAllB`), on the closure of a `Nat`-parameter root
(`groundShapeCheckSrcAT`) or of a standard-input root (`groundShapeCheckStdinAT`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (CId Program)
open IxCC.Grounding

/-- The constants of `Sl` a per-constant decision refuses, for the refusal message. -/
def refusedIn (Sl : List CId) (ok : CId → Bool) : List CId :=
  Sl.filter fun c => !ok c

/-- **The trap-free decisions on a closure**, refusing by name: the strict `let` check
(`trapFree.lets`), an in-range theorem at every `getInternal` entry (`trapFree.arrayLt`), the
empty shape at every empty recursor (`trapFree.emptyRec`) and at every empty `case` entry
(`trapFree.emptyCases`), in that order. -/
def trapFreeGate (src : Program) (env' : KEnv) (κ : CId → KKey) (ak : ArrayKeys)
    (lo : ListOpsKeys) (lt : CId → Option KKey) (Sl : List CId) : Except String Unit :=
  if Sl.all (strictLetsLB src env' κ) then
    if arrayLtAllB src env' κ ak lo lt Sl then
      if emptyRecsAllB src env' κ Sl then
        if emptyCasesAllB src env' κ Sl then .ok ()
        else .error s!"trapFree.emptyCases: a case entry of an empty kind lacks the empty \
          shape at {refusedIn Sl (emptyCasesAtB src env' κ)}"
      else .error s!"trapFree.emptyRec: a recursor of an empty kind lacks the empty shape at \
        {refusedIn Sl (emptyRecAtB src env' κ)}"
    else .error s!"trapFree.arrayLt: no checked in-range theorem for the getInternal entries \
      {refusedIn Sl (arrayLtAtB src env' κ ak lo lt)}"
  else .error s!"trapFree.lets: a relevant dead let with a non-inert value or a closure-capture \
    let without a witnessed domain at {refusedIn Sl (strictLetsLB src env' κ)}"

theorem trapFreeGate_ok {src : Program} {env' : KEnv} {κ : CId → KKey} {ak : ArrayKeys}
    {lo : ListOpsKeys} {lt : CId → Option KKey} {Sl : List CId}
    (h : trapFreeGate src env' κ ak lo lt Sl = .ok ()) :
    Sl.all (strictLetsLB src env' κ) = true ∧ arrayLtAllB src env' κ ak lo lt Sl = true ∧
      emptyRecsAllB src env' κ Sl = true ∧ emptyCasesAllB src env' κ Sl = true := by
  unfold trapFreeGate at h
  split at h
  · rename_i hl
    split at h
    · rename_i hlt
      split at h
      · rename_i hrec
        split at h
        · rename_i hcase
          exact ⟨hl, hlt, hrec, hcase⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **`trapFreeGate` on the closure `Sl` of a kernel's reading**: on `selEnv` of `Sl`, with the
array keys of the kernel's environment and `ltKeys` read through the kernel's key map. -/
def trapFreeOn (k : Src.KernelFront.Kernel) (src : Program) (ltKeys : List (CId × Ixon.Address))
    (Sl : List CId) : Except String Unit :=
  let κ := keyMap k.rd
  let env' := selEnv src k.acc.env κ Sl
  let key : Ixon.Address → Option KKey :=
    fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
  let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
  let lt : CId → Option KKey := fun c => (ltKeys.lookup c).bind key
  trapFreeGate src env' κ aux.ak aux.lo lt Sl

/-- **The array grounding check with the trap-allowing shape check, trap-free**:
`groundShapeCheckSrcA`, and `trapFreeOn` the root's closure `Sl` (as `groundCheckA` builds it):
the strict `let` check, the in-range theorem at every `getInternal` entry, and the empty shape at
every empty eliminator. `ltKeys` maps a `getInternal` entry to the address of its in-range
theorem; an entry it does not map is refused. A refusal names the part and the constants. -/
def groundShapeCheckSrcAT (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (sc : SrcShape.Cert) (ltKeys : List (CId × Ixon.Address)) (target : Ixon.Address) :
    Except String Abi :=
  match groundShapeCheckSrcA k src checked ann view sc target with
  | .error e => .error e
  | .ok abi =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match trapFreeOn k src ltKeys (slWithArraysP src (closureOf src root)) with
      | .ok () => .ok abi
      | .error e => .error e

/-- **The standard-input grounding check, trap-free**: `groundShapeCheckStdinA`, and
`trapFreeOn` the byte root's closure (`closureOfStdin`, as `groundCheckStdinA` builds it). -/
def groundShapeCheckStdinAT (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (ids : Exe.ByteArrayIds) (sc : SrcShape.Cert) (ltKeys : List (CId × Ixon.Address))
    (target : Ixon.Address) : Except String Abi :=
  match groundShapeCheckStdinA k src checked ann view ids sc target with
  | .error e => .error e
  | .ok abi =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match trapFreeOn k src ltKeys (closureOfStdin src root ids) with
      | .ok () => .ok abi
      | .error e => .error e

/-- **The `Nat` library entries' grounding check, trap-free**: `groundNatEntries` followed by
`trapFreeGate` directly on `k.acc.env` over `natEntryClosure src E` (no `selEnv` retyping,
matching `groundOkNatEntriesB`). No entry: nothing to check. -/
def groundNatEntriesT (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (E : List (Lam.Prim × CId × CId)) (ltKeys : List (CId × Ixon.Address)) : Except String Unit :=
  match E with
  | [] => .ok ()
  | _ :: _ =>
    match groundNatEntries k src ann E with
    | .error e => .error e
    | .ok () =>
      let κ := keyMap k.rd
      let Sl := natEntryClosure src E
      let key : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
      let lt : CId → Option KKey := fun c => (ltKeys.lookup c).bind key
      trapFreeGate src k.acc.env κ aux.ak aux.lo lt Sl

end IxCC.Correct
