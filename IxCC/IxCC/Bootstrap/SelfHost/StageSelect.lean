import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.XvCodec
import IxCC.Bootstrap.SelfHost.SelectClean
import IxCC.Xv.Select.Driver

/-!
# Self-Hosted Compiler Stage: Full Instruction Selection (`LowerOut` → `XvOut`)

Parity instruction selection matching `IxCC.Xv.Select.selectFor (some isa)` bit-for-bit,
factored into three balanced composable pure-Ix entry roots (staying well within IxCC's
`maxBackWork = 2^28` per-object budget):

1. **`stageSelectRun`** (`LowerOut` → `XvOut`):
   - Decodes `isa` from `(flags >>> 6) &&& 0x03` (`0` = `.base`, `1` = `.modern`, `2` = `.avx512`, `3` = error).
   - Runs first-order scalar selection (`SelectClean.selectRaw`, emitting `mulx` for widening multiplies),
     16-byte `Vec16.optFuncLinear` (`zero16`), `SinkJump.optFunc`, and `RegSimd` (`optFuncWithClean isa`).
2. **`stageSelectSimdRun`** (`XvOut` → `XvOut`):
   - Runs `RegSimdMulti` (`optFuncMultiClean`) and `RegSimdU8` (`optFuncU8Clean`) 128-bit SSE2 SLP vectorization.
3. **`stageSelectSchedRun`** (`XvOut` → `XvOut`):
   - Runs `RegSimdU64` (`optFuncU64Clean`), `LoopXmm.optFunc`, `CarryChain.optFunc`,
     `IxCC.Xv.Select.retarget isa` (`mul` demotion on `.base`, BMI2 `shlx`/`shrx`/`sarx`/`rorx`
     + ADX `adcx`/`adox` dual-carry fusion on `.modern`/`.avx512`), `Schedule.optProgram`,
     and fail-closed `progAllowsIsa isa` verification.

Note on `instListEq`: `IxCC.Xv.Select.RegSimd*.findBlockPlan*` and `RegSimdU8.validateEq16Slice`
call Lean's auto-derived `instDecidableEqInst` solely for `body == pfx ++ run ++ sfx` (and
`vec == eq16VecSeq ...`). Lean's derived `DecidableEq` on `Inst` expands into a ~6,000-block
`match_on_same_ctor` function that stalls host `ixcc` backend passes. The thin wrappers below
call every `RegSimd*` analysis/synthesis/validator helper directly and replace only that
`List (Inst VReg)` equality check with structural `instListEq`, preserving 100% bit-for-bit
equivalence with `IxCC.Xv.Select.selectFor (some isa)`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageSelect

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LirCodec
open IxCC.Bootstrap.SelfHost.XvCodec
open IxCC.Lir (VReg Label)
open IxCC.Xv (VProgram Func Block Inst Term Base Amode XArg VecInst)
open IxCC.Xv.Select (IsaTarget)

/-! ## Compact Structural Equality on `Inst VReg` (Avoids Derived `instDecidableEqInst`) -/

private def baseEq : Base VReg → Base VReg → Bool
  | .r a, .r b => a == b
  | .ctx, .ctx => true
  | _, _ => false

private def optBaseEq : Option (Base VReg) → Option (Base VReg) → Bool
  | none, none => true
  | some a, some b => baseEq a b
  | _, _ => false

private def optIdxEq : Option (VReg × IxCC.X86.Scale) → Option (VReg × IxCC.X86.Scale) → Bool
  | none, none => true
  | some (r1, s1), some (r2, s2) => r1 == r2 && s1 == s2
  | _, _ => false

private def amodeEq (a b : Amode VReg) : Bool :=
  optBaseEq a.base b.base && optIdxEq a.index b.index && a.disp == b.disp

private def optAmodeEq : Option (Amode VReg) → Option (Amode VReg) → Bool
  | none, none => true
  | some a, some b => amodeEq a b
  | _, _ => false

private def xargEq : XArg VReg → XArg VReg → Bool
  | .r a, .r b => a == b
  | .m a, .m b => amodeEq a b
  | .i a, .i b => a == b
  | _, _ => false

private def listEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEq eq as bs
  | _, _ => false

private def chainPartEq (p q : IxCC.X86.Op × List VReg × List (XArg VReg)) : Bool :=
  p.1 == q.1 && p.2.1 == q.2.1 && listEq xargEq p.2.2 q.2.2

private def vecInstEq : VecInst VReg → VecInst VReg → Bool
  | .vload128 d1 s1, .vload128 d2 s2 => d1 == d2 && amodeEq s1 s2
  | .vstore128 d1 s1, .vstore128 d2 s2 => amodeEq d1 d2 && s1 == s2
  | .vmov d1 s1, .vmov d2 s2 => d1 == d2 && s1 == s2
  | .vzero d1, .vzero d2 => d1 == d2
  | .vbin o1 d1 s1, .vbin o2 d2 s2 => o1 == o2 && d1 == d2 && s1 == s2
  | .vshift o1 d1 i1, .vshift o2 d2 i2 => o1 == o2 && d1 == d2 && i1 == i2
  | .vpshufd d1 s1 i1, .vpshufd d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .vmovdFromGpr d1 s1, .vmovdFromGpr d2 s2 => d1 == d2 && s1 == s2
  | .vmovdToGpr d1 s1, .vmovdToGpr d2 s2 => d1 == d2 && s1 == s2
  | .vmovqFromGpr d1 s1, .vmovqFromGpr d2 s2 => d1 == d2 && s1 == s2
  | .vmovqToGpr d1 s1, .vmovqToGpr d2 s2 => d1 == d2 && s1 == s2
  | .vpmovmskb d1 s1, .vpmovmskb d2 s2 => d1 == d2 && s1 == s2
  | _, _ => false

private def instEq : Inst VReg → Inst VReg → Bool
  | .op o1 d1 a1, .op o2 d2 a2 => o1 == o2 && d1 == d2 && listEq xargEq a1 a2
  | .fused p1 pa1 q1 d1 ca1, .fused p2 pa2 q2 d2 ca2 =>
      p1 == p2 && listEq xargEq pa1 pa2 && q1 == q2 && d1 == d2 && listEq xargEq ca1 ca2
  | .chain ps1, .chain ps2 => listEq chainPartEq ps1 ps2
  | .move d1 s1, .move d2 s2 => d1 == d2 && s1 == s2
  | .zero x1, .zero x2 => x1 == x2
  | .call f1 a1 r1, .call f2 a2 r2 => f1 == f2 && a1 == a2 && r1 == r2
  | .vec16 o1 d1 s11 s12, .vec16 o2 d2 s21 s22 =>
      o1 == o2 && amodeEq d1 d2 && optAmodeEq s11 s21 && optAmodeEq s12 s22
  | .vec v1, .vec v2 => vecInstEq v1 v2
  | _, _ => false

private def instListEq (xs ys : List (Inst VReg)) : Bool :=
  listEq instEq xs ys

/-! ## Clean Wrappers Avoiding Derived `instDecidableEqInst` -/

private def findBlockPlanWithClean (isa : IsaTarget) (b : Block VReg) :
    Option IxCC.Xv.Select.RegSimd.SlicePlan :=
  let body := b.body.toList
  let runs := IxCC.Xv.Select.RegSimd.findEligibleRuns body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := IxCC.Xv.Select.RegSimd.trimRunToMem32 rawStart rawRun
    if run.length < 8 then none
    else
      match IxCC.Xv.Select.RegSimd.inferRows? run with
      | none => none
      | some (base, rowOffs) =>
        match IxCC.Xv.Select.RegSimd.slpSynthesizeWith isa base rowOffs run with
        | none => none
        | some vec =>
          if !(vec.length < run.length) then none
          else
            let dead := IxCC.Xv.Select.RegSimd.sliceDefs run
            if !IxCC.Xv.Select.RegSimd.validateVecSlice base rowOffs run vec dead then none
            else
              let pfx := body.take startIdx
              let sfx := body.drop (startIdx + run.length)
              if !instListEq body (pfx ++ run ++ sfx) then none
              else some { pfx, slice := run, vec, sfx, base, rowOffs, dead }

private def optFuncRegSimdWithClean (isa : IsaTarget) (f : Func VReg) : Func VReg :=
  if IxCC.Xv.Select.RegSimd.funcHasVec f || !IxCC.Xv.Select.RegSimd.hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanWithClean isa b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let dead := plans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      if plans.all (IxCC.Xv.Select.RegSimd.planAvoids dead) then
        { f with blocks := (plans.map IxCC.Xv.Select.RegSimd.applyPlan).toArray }
      else f

private def findBlockPlanMultiClean (b : Block VReg) :
    Option IxCC.Xv.Select.RegSimdMulti.MultiPlan :=
  let body := b.body.toList
  let runs := IxCC.Xv.Select.RegSimd.findEligibleRuns body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := IxCC.Xv.Select.RegSimd.trimRunToMem32 rawStart rawRun
    if run.length < 8 then none
    else
      match IxCC.Xv.Select.RegSimdMulti.inferMultiLayout? run with
      | none => none
      | some L =>
        match IxCC.Xv.Select.RegSimdMulti.slpSynthesizeMulti L run with
        | none => none
        | some vec =>
          let dead := IxCC.Xv.Select.RegSimd.sliceDefs run
          match IxCC.Xv.Select.RegSimdMulti.validateMultiSlice L run vec dead with
          | none => none
          | some needsGuard =>
            let cost := vec.length + if needsGuard then 4 else 0
            if !(cost < run.length) then none
            else
              let pfx := body.take startIdx
              let sfx := body.drop (startIdx + run.length)
              if !instListEq body (pfx ++ run ++ sfx) then none
              else some { pfx, slice := run, vec, sfx, layout := L, dead, needsGuard }

private def optFuncRegSimdMultiClean (f : Func VReg) : Func VReg :=
  if IxCC.Xv.Select.RegSimd.funcHasVec f || !IxCC.Xv.Select.RegSimdMulti.hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanMultiClean b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.needsGuard | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => ({ params := [], body := #[], term := .trap }, none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.needsGuard then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let maxV := IxCC.Xv.Select.RegSimdMulti.maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      if !effPlans.all (IxCC.Xv.Select.RegSimdMulti.planAvoidsMulti dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (IxCC.Xv.Select.RegSimdMulti.applyNoGuard id)).toArray }
        | some l0 =>
            let remap := IxCC.Xv.Select.RegSimdMulti.shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.needsGuard then
                      let bGuard : Block VReg :=
                        { params := b.params
                          body := (sp.pfx ++ IxCC.Xv.Select.RegSimdMulti.guardInsts sp.layout t1 t2 t3).toArray
                          term := IxCC.Xv.Select.RegSimdMulti.guardTerm sp.layout t3 (l0 + 1) (l0 + 2)
                          cold := b.cold }
                      let bFast : Block VReg :=
                        { params := []
                          body := (sp.vec.map Inst.vec).toArray
                          term := .jmp { target := l0 + 3 }
                          cold := b.cold }
                      let bSlow : Block VReg :=
                        { params := []
                          body := sp.slice.toArray
                          term := .jmp { target := l0 + 3 }
                          cold := true }
                      let bJoin : Block VReg :=
                        { params := []
                          body := sp.sfx.toArray
                          term := IxCC.Xv.Select.RegSimdMulti.mapTerm remap b.term
                          cold := b.cold }
                      [bGuard, bFast, bSlow, bJoin]
                    else
                      [IxCC.Xv.Select.RegSimdMulti.applyNoGuard remap (b, some sp)]
                | some (b, none) =>
                    [IxCC.Xv.Select.RegSimdMulti.applyNoGuard remap (b, none)]
            { f with blocks := newBlocks.toArray }

private def validateEq16SliceClean (L : IxCC.Xv.Select.RegSimdU8.LayoutU8)
    (slice vec : List (Inst VReg)) (dead : List VReg) : Bool :=
  if !L.ok || !L.dstRows.isEmpty then false
  else if !L.src.safe slice dead || !L.src2.safe slice dead then false
  else
    match slice.reverse with
    | lastInst :: revBody =>
        match IxCC.Xv.Select.RegSimdU8.matchZeroTest? lastInst with
        | none => false
        | some (acc, res, cond, needsU8) =>
            let body := revBody.reverse
            if !IxCC.Xv.Select.RegSimd.defsInDead body dead || dead.contains res then false
            else
              match IxCC.Xv.Select.RegSimdU8.symExecScalarU8 L body with
              | none => false
              | some sc =>
                  if sc.seenDstWrite then false
                  else if !((List.range 16).all fun k => sc.srcReadMask.getD k false) then false
                  else if !((List.range 16).all fun k => sc.src2ReadMask.getD k false) then false
                  else
                    match sc.regs.get? acc with
                    | some (accId, isU8) =>
                        if (needsU8 && !isU8) || !IxCC.Xv.Select.RegSimdU8.isXorOrAll16 sc.dag accId then false
                        else
                          match vec with
                          | [_, _, _, .vec (.vpmovmskb tmp .xmm0), _] =>
                              dead.contains tmp && tmp != res &&
                              !L.src.uses.contains tmp && !L.src2.uses.contains tmp &&
                              instListEq vec (IxCC.Xv.Select.RegSimdU8.eq16VecSeq L tmp res cond)
                          | _ => false
                    | none => false
    | [] => false

private def findBlockPlanU8Clean (b : Block VReg) (nextFreshVReg : VReg) :
    Option (IxCC.Xv.Select.RegSimdU8.PlanU8 × VReg) :=
  let body := b.body.toList
  let runs := IxCC.Xv.Select.RegSimdU8.findEligibleRunsU8 body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := IxCC.Xv.Select.RegSimdU8.trimRunToMem8 rawStart rawRun
    if run.length < 16 then none
    else
      let memPlan? : Option (IxCC.Xv.Select.RegSimdU8.PlanU8 × VReg) :=
        match IxCC.Xv.Select.RegSimdU8.inferMemLayoutU8? run with
        | none => none
        | some L =>
          match IxCC.Xv.Select.RegSimdU8.slpSynthesizeU8 L run nextFreshVReg with
          | none => none
          | some (vec, usedTmps) =>
            let dead := usedTmps ++ IxCC.Xv.Select.RegSimd.sliceDefs run
            match IxCC.Xv.Select.RegSimdU8.validateU8Slice L run vec dead with
            | none => none
            | some needsGuard =>
              let cost := vec.length + if needsGuard then 4 else 0
              if !(cost < run.length) then none
              else
                let pfx := body.take startIdx
                let sfx := body.drop (startIdx + run.length)
                if !instListEq body (pfx ++ run ++ sfx) then none
                else some ({ pfx, slice := run, vec, sfx, layout := L, dead, needsGuard, isEq16 := false },
                           nextFreshVReg + usedTmps.length)
      match memPlan? with
      | some p => some p
      | none =>
          match IxCC.Xv.Select.RegSimdU8.inferEq16Layout? run with
          | none => none
          | some (L, res, cond) =>
            let tmp := nextFreshVReg
            let vec := IxCC.Xv.Select.RegSimdU8.eq16VecSeq L tmp res cond
            let dead := tmp :: (IxCC.Xv.Select.RegSimd.sliceDefs run).filter (· != res)
            if !validateEq16SliceClean L run vec dead || !(vec.length < run.length) then none
            else
              let pfx := body.take startIdx
              let sfx := body.drop (startIdx + run.length)
              if !instListEq body (pfx ++ run ++ sfx) then none
              else some ({ pfx, slice := run, vec, sfx, layout := L, dead, needsGuard := false, isEq16 := true },
                         nextFreshVReg + 1)

private def optFuncRegSimdU8Clean (f : Func VReg) : Func VReg :=
  if IxCC.Xv.Select.RegSimd.funcHasVec f || !IxCC.Xv.Select.RegSimdU8.hasCandidate f then f
  else
    let maxV := IxCC.Xv.Select.RegSimdMulti.maxVRegFunc f
    let t1 : VReg := maxV + 1
    let t2 : VReg := maxV + 2
    let t3 : VReg := maxV + 3
    let (_, revPlans) :=
      f.blocks.toList.foldl (init := (maxV + 4, [])) fun (nxt, acc) b =>
        match findBlockPlanU8Clean b nxt with
        | some (sp, nxt') => (nxt', (b, some sp) :: acc)
        | none => (nxt, (b, none) :: acc)
    let plans := revPlans.reverse
    if plans.all (fun p => p.2.isNone) then f
    else
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.needsGuard | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => ({ params := [], body := #[], term := .trap }, none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.needsGuard then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      if !effPlans.all (IxCC.Xv.Select.RegSimdU8.planAvoidsU8 dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (IxCC.Xv.Select.RegSimdU8.applyNoGuardU8 id)).toArray }
        | some l0 =>
            let remap := IxCC.Xv.Select.RegSimdMulti.shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.needsGuard then
                      let bGuard : Block VReg :=
                        { params := b.params
                          body := (sp.pfx ++ IxCC.Xv.Select.RegSimdU8.guardInstsU8 sp.layout t1 t2 t3).toArray
                          term := IxCC.Xv.Select.RegSimdU8.guardTermU8 sp.layout t3 (l0 + 1) (l0 + 2)
                          cold := b.cold }
                      let bFast : Block VReg :=
                        { params := []
                          body := sp.vec.toArray
                          term := .jmp { target := l0 + 3 }
                          cold := b.cold }
                      let bSlow : Block VReg :=
                        { params := []
                          body := sp.slice.toArray
                          term := .jmp { target := l0 + 3 }
                          cold := true }
                      let bJoin : Block VReg :=
                        { params := []
                          body := sp.sfx.toArray
                          term := IxCC.Xv.Select.RegSimdMulti.mapTerm remap b.term
                          cold := b.cold }
                      [bGuard, bFast, bSlow, bJoin]
                    else
                      [IxCC.Xv.Select.RegSimdU8.applyNoGuardU8 remap (b, some sp)]
                | some (b, none) =>
                    [IxCC.Xv.Select.RegSimdU8.applyNoGuardU8 remap (b, none)]
            { f with blocks := newBlocks.toArray }

private def findBlockPlanU64Clean (b : Block VReg) :
    Option IxCC.Xv.Select.RegSimdU64.PlanU64 :=
  let body := b.body.toList
  let runs := IxCC.Xv.Select.RegSimdU64.findEligibleRunsU64 body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := IxCC.Xv.Select.RegSimdU64.trimRunToMem64 rawStart rawRun
    if run.length < 2 then none
    else
      match IxCC.Xv.Select.RegSimdU64.inferLayoutU64? run with
      | none => none
      | some L =>
        match IxCC.Xv.Select.RegSimdU64.slpSynthesizeU64 L run with
        | none => none
        | some vec =>
          let dead := IxCC.Xv.Select.RegSimd.sliceDefs run
          match IxCC.Xv.Select.RegSimdU64.validateU64Slice L run vec dead with
          | none => none
          | some guards =>
            let lenOk := if guards.any then vec.length < run.length else vec.length ≤ run.length
            if !lenOk then none
            else
              let pfx := body.take startIdx
              let sfx := body.drop (startIdx + run.length)
              if !instListEq body (pfx ++ run ++ sfx) then none
              else some { pfx, slice := run, vec, sfx, layout := L, dead, guards }

private def optFuncRegSimdU64Clean (f : Func VReg) : Func VReg :=
  if IxCC.Xv.Select.RegSimd.funcHasVec f || !IxCC.Xv.Select.RegSimdU64.hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanU64Clean b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.guards.any | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => ({ params := [], body := #[], term := .trap }, none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.guards.any then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let maxV := IxCC.Xv.Select.RegSimdMulti.maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let t4 : VReg := maxV + 4
      let t5 : VReg := maxV + 5
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with
        | some _ => t1 :: t2 :: t3 :: t4 :: t5 :: deadBase
        | none => deadBase
      if !effPlans.all (IxCC.Xv.Select.RegSimdU64.planAvoidsU64 dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (IxCC.Xv.Select.RegSimdU64.applyNoGuardU64 id)).toArray }
        | some l0 =>
            let remap := IxCC.Xv.Select.RegSimdMulti.shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.guards.any then
                      let bGuard : Block VReg :=
                        { params := b.params
                          body := (sp.pfx ++ IxCC.Xv.Select.RegSimdU64.guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).toArray
                          term := IxCC.Xv.Select.RegSimdU64.guardTermU64 sp.layout sp.guards t3 t5 (l0 + 1) (l0 + 2)
                          cold := b.cold }
                      let bFast : Block VReg :=
                        { params := []
                          body := (sp.vec.map Inst.vec).toArray
                          term := .jmp { target := l0 + 3 }
                          cold := b.cold }
                      let bSlow : Block VReg :=
                        { params := []
                          body := sp.slice.toArray
                          term := .jmp { target := l0 + 3 }
                          cold := true }
                      let bJoin : Block VReg :=
                        { params := []
                          body := sp.sfx.toArray
                          term := IxCC.Xv.Select.RegSimdMulti.mapTerm remap b.term
                          cold := b.cold }
                      [bGuard, bFast, bSlow, bJoin]
                    else
                      [IxCC.Xv.Select.RegSimdU64.applyNoGuardU64 remap (b, some sp)]
                | some (b, none) =>
                    [IxCC.Xv.Select.RegSimdU64.applyNoGuardU64 remap (b, none)]
            { f with blocks := newBlocks.toArray }

/-! ## Clean CarryChain & ADX Wrappers (Avoids Overlapping `::` Pattern Blowup) -/

private def isMemArgC : XArg VReg → Bool
  | .m _ => true
  | _ => false

private def isSimpleInstC : Inst VReg → Bool
  | .op .. | .move .. | .zero .. => true
  | _ => false

private def isPureStoreC : Inst VReg → Bool
  | .op _ [] _ => true
  | _ => false

private def isRegOnlyHoistC : Inst VReg → Bool
  | .move .. | .zero .. => true
  | .op o (_ :: _) args =>
      (IxCC.X86.desc o).stack == .none && (IxCC.X86.desc o).vecSem.isNone &&
      args.all (fun a => !isMemArgC a)
  | _ => false

private def regsDisjC (xs ys : List VReg) : Bool :=
  xs.all fun x => !ys.contains x

private def canHoistC (c1Uses c1Defs : List VReg) (i : Inst VReg) : Bool :=
  isSimpleInstC i && !isPureStoreC i &&
  regsDisjC i.uses c1Defs && regsDisjC i.defs (c1Uses ++ c1Defs)

private def scanWindowClean
    (parts1 : List (IxCC.X86.Op × List VReg × List (XArg VReg)))
    (c1Uses c1Defs : List VReg) :
    Nat → Bool → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) →
    Option IxCC.Xv.Select.CarryChain.FuseMatch
  | 0, _, _, _, _ => none
  | limit + 1, inSink, hoistRev, sinkRev, rest =>
      match rest with
      | [] => none
      | i :: tl =>
          let matched : Option IxCC.Xv.Select.CarryChain.FuseMatch :=
            match i, tl with
            | .zero z, .chain parts2 :: after =>
                match IxCC.Xv.Select.CarryChain.trySplice parts1 z parts2 with
                | some (fused, c) =>
                    let sink := sinkRev.reverse
                    let p2Defs := parts2.flatMap (·.2.1)
                    let sinkUses := sink.flatMap Inst.uses
                    if regsDisjC sinkUses (z :: c :: p2Defs) &&
                       regsDisjC (after.flatMap Inst.uses) [c, z] then
                      some { hoist := hoistRev.reverse, fused, sink, after,
                             deadCarry := c, deadZero := z, parts2 }
                    else none
                | none => none
            | _, _ => none
          match matched with
          | some m => some m
          | none =>
              if !inSink && canHoistC c1Uses c1Defs i then
                scanWindowClean parts1 c1Uses c1Defs limit false (i :: hoistRev) sinkRev tl
              else if inSink && isRegOnlyHoistC i && canHoistC c1Uses c1Defs i &&
                      regsDisjC i.defs (sinkRev.flatMap Inst.uses) then
                scanWindowClean parts1 c1Uses c1Defs limit true (i :: hoistRev) sinkRev tl
              else if isPureStoreC i then
                scanWindowClean parts1 c1Uses c1Defs limit true hoistRev (i :: sinkRev) tl
              else none

private def fuseStepClean : List (Inst VReg) → Option (List (Inst VReg) × List VReg)
  | [] => none
  | i :: rest =>
      let res : Option (List (Inst VReg) × List VReg) :=
        match i with
        | .chain parts1 =>
            let c1 : Inst VReg := .chain parts1
            let lim := min 64 (rest.length + 1)
            match scanWindowClean parts1 c1.uses c1.defs lim false [] [] rest with
            | some m => some (m.hoist ++ (.chain m.fused :: m.sink) ++ m.after, [m.deadCarry, m.deadZero])
            | none => none
        | _ => none
      match res with
      | some r => some r
      | none => (fuseStepClean rest).map fun (r', d) => (i :: r', d)

private def fuseSegFuelClean : Nat → List (Inst VReg) → List (Inst VReg) × List VReg
  | 0, is => (is, [])
  | fuel + 1, is =>
      match fuseStepClean is with
      | some (is', dead) =>
          let (out, more) := fuseSegFuelClean fuel is'
          (out, dead ++ more)
      | none => (is, [])

private def fuseRunsClean : List (Inst VReg) → List (Inst VReg) → List (List (Inst VReg) × List VReg)
  | accRev, [] =>
      if accRev.isEmpty then []
      else
        let seg := accRev.reverse
        [fuseSegFuelClean seg.length seg]
  | accRev, i :: rest =>
      match i with
      | .call .. =>
          let pfx := if accRev.isEmpty then [] else [fuseSegFuelClean accRev.length accRev.reverse]
          pfx ++ [([i], [])] ++ fuseRunsClean [] rest
      | _ => fuseRunsClean (i :: accRev) rest

private def carryOptFuncClean (f : Func VReg) : Func VReg :=
  if !IxCC.Xv.Select.CarryChain.hasChainCandidate f then f
  else
    let pairs := f.blocks.toList.map fun b =>
      let segs := fuseRunsClean [] b.body.toList
      let body' := (segs.map (·.1)).flatten
      let dead := segs.flatMap (·.2)
      ({ b with body := body'.toArray }, dead)
    let dead := pairs.flatMap (·.2)
    if dead.isEmpty then f
    else
      let blocks := pairs.map (·.1)
      if blocks.all (IxCC.Xv.Select.CarryChain.blockAvoids dead) then
        { f with blocks := blocks.toArray }
      else f

private def scanAdxZeroPfxClean (z : VReg) : Nat → List (Inst VReg) → List (Inst VReg) →
    Option (List (Inst VReg) × List (IxCC.X86.Op × List VReg × List (XArg VReg)) × List (Inst VReg))
  | 0, _, _ => none
  | lim + 1, preRev, rest =>
      match rest with
      | [] => none
      | i :: tl =>
          match i with
          | .chain p1 => some (preRev.reverse, p1, tl)
          | _ =>
              if isSimpleInstC i && !isPureStoreC i && !i.defs.contains z then
                scanAdxZeroPfxClean z lim (i :: preRev) tl
              else none

private def scanAdxWinClean (zeroReg? : Option VReg)
    (parts1 : List (IxCC.X86.Op × List VReg × List (XArg VReg)))
    (c1Uses c1Defs : List VReg) :
    Nat → Bool → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) →
    Option IxCC.Xv.Select.CarryChain.AdxMatch
  | 0, _, _, _, _, _ => none
  | limit + 1, inSink, midRev, hoistRev, sinkRev, rest =>
      match rest with
      | [] => none
      | i :: tl =>
          let matched : Option IxCC.Xv.Select.CarryChain.AdxMatch :=
            match i with
            | .chain parts2 =>
                match IxCC.Xv.Select.CarryChain.tryDualAdx zeroReg? parts1 parts2 with
                | some fused =>
                    let hoist := hoistRev.reverse
                    let sink := sinkRev.reverse
                    let p2Defs := parts2.flatMap (·.2.1)
                    let sinkUses := sink.flatMap Inst.uses
                    let hoistZeroOk := match zeroReg? with
                      | none => true
                      | some z => !(hoist.flatMap Inst.defs).contains z
                    if hoistZeroOk && regsDisjC sinkUses p2Defs then
                      some { mid := midRev.reverse, hoist, fused, sink, after := tl, parts2 }
                    else none
                | none => none
            | _ => none
          match matched with
          | some m => some m
          | none =>
              if !inSink && canHoistC c1Uses c1Defs i then
                scanAdxWinClean zeroReg? parts1 c1Uses c1Defs limit false (i :: midRev) (i :: hoistRev) sinkRev tl
              else if inSink && isRegOnlyHoistC i && canHoistC c1Uses c1Defs i &&
                      regsDisjC i.defs (sinkRev.flatMap Inst.uses) then
                scanAdxWinClean zeroReg? parts1 c1Uses c1Defs limit true (i :: midRev) (i :: hoistRev) sinkRev tl
              else if isPureStoreC i then
                scanAdxWinClean zeroReg? parts1 c1Uses c1Defs limit true (i :: midRev) hoistRev (i :: sinkRev) tl
              else none

private def optAdxStepClean : List (Inst VReg) → Option (List (Inst VReg) × List (Inst VReg))
  | [] => none
  | i :: rest =>
      let lim := min 64 (rest.length + 1)
      match i with
      | .zero z =>
          match scanAdxZeroPfxClean z lim [] rest with
          | some (pre, p1, rest1) =>
              let c1 : Inst VReg := .chain p1
              let lim1 := min 64 (rest1.length + 1)
              match scanAdxWinClean (some z) p1 c1.uses c1.defs lim1 false [] [] [] rest1 with
              | some m => some (.zero z :: pre ++ (m.hoist ++ (.chain m.fused :: m.sink)), m.after)
              | none => some ([.zero z], rest)
          | none => some ([.zero z], rest)
      | .chain p1 =>
          let c1 : Inst VReg := .chain p1
          match scanAdxWinClean none p1 c1.uses c1.defs lim false [] [] [] rest with
          | some m => some (m.hoist ++ (.chain m.fused :: m.sink), m.after)
          | none => some ([.chain p1], rest)
      | _ => some ([i], rest)

private def optAdxGoClean : Nat → List (Inst VReg) → List (Inst VReg)
  | 0, xs => xs
  | n + 1, xs =>
      match optAdxStepClean xs with
      | none => []
      | some (tgt, rest) => tgt ++ optAdxGoClean n rest

private def adxFuncClean (f : Func VReg) : Func VReg :=
  if !IxCC.Xv.Select.CarryChain.hasChainCandidate f then f
  else
    { f with blocks := (f.blocks.toList.map fun b =>
        { b with body := (optAdxGoClean b.body.size b.body.toList).toArray }).toArray }

private def retargetFuncClean (t : IsaTarget) (f : Func VReg) : Func VReg :=
  let f1 := { f with blocks := (f.blocks.toList.map (IxCC.Xv.Select.retargetBlock t)).toArray }
  match t with
  | .base => IxCC.Xv.Select.Schedule.optFunc f1
  | .modern | .avx512 => IxCC.Xv.Select.Schedule.optFunc (adxFuncClean f1)

/-! ## Stage Entry Points -/

private def mapVFuncs (f : Func VReg → Func VReg) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map f).toArray }

private def decodeIsa (flags : UInt8) : Except (UInt8 × String) IsaTarget :=
  let isaBits : UInt8 := (flags >>> 6) &&& 0x03
  match IsaTarget.ofUInt8? isaBits with
  | some isa => .ok isa
  | none => .error (2, s!"select: unsupported isa code {isaBits}")

private def handleSelect (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeLowerOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    match decodeIsa inp.flags with
    | .error e => .error e
    | .ok isa =>
      match IxCC.Bootstrap.SelfHost.SelectClean.selectRaw inp.lir with
      | .error e => .error (1, e)
      | .ok xv0 =>
        let xv := mapVFuncs (fun f =>
          optFuncRegSimdWithClean isa
            (IxCC.Xv.Select.SinkJump.optFunc
              (IxCC.Xv.Select.Vec16.optFuncLinear f))) xv0
        let out : XvOut :=
          { cmd := inp.cmd
            flags := inp.flags
            packTail := inp.packTail
            rootAddr := inp.rootAddr
            reachedCount := inp.reachedCount
            useCells := inp.useCells
            xv
            envAllowRbp := inp.envAllowRbp
            envClobbers := inp.envClobbers
            reps := inp.reps }
        let payload := encodeXvOut out
        .ok (s!"select1 ({isa.name}): xvFuncs={xv.funcs.size} wire={payload.size}B", payload)

private def handleSelectSimd (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeXvOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let xv := mapVFuncs (fun f =>
      optFuncRegSimdU8Clean (optFuncRegSimdMultiClean f)) inp.xv
    let out : XvOut := { inp with xv }
    let payload := encodeXvOut out
    .ok (s!"select2-simd: xvFuncs={xv.funcs.size} wire={payload.size}B", payload)

private def handleSelectSched (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeXvOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    match decodeIsa inp.flags with
    | .error e => .error e
    | .ok isa =>
      let xv1 := mapVFuncs (fun f =>
        retargetFuncClean isa
          (carryOptFuncClean
            (IxCC.Xv.Select.LoopXmm.optFunc
              (optFuncRegSimdU64Clean f)))) inp.xv
      let xv := IxCC.Xv.Select.Schedule.optProgram xv1
      if !IxCC.Xv.Select.progAllowsIsa isa xv then
        .error (1, s!"select: emitted program violates ISA profile {isa.name}")
      else
        let out : XvOut := { inp with xv }
        let payload := encodeXvOut out
        .ok (s!"select3 ({isa.name}): xvFuncs={xv.funcs.size} wire={payload.size}B", payload)

def stageSelectRun (req : ByteArray) : ByteArray :=
  match handleSelect req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

def stageSelectSimdRun (req : ByteArray) : ByteArray :=
  match handleSelectSimd req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

def stageSelectSchedRun (req : ByteArray) : ByteArray :=
  match handleSelectSched req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageSelect
