import IxCK.Experimental.X86.Checker

/-!
# Native Lean 4 (`leanc -O3`) Baseline & Mathlib Parity Driver (`tools/ixck-x86/IxckX86LeanBench.lean`)

Runs the exact same `Ix.Experimental.X86` functions (`x86SelfTest`, `x86EnvEmpty`,
`x86EnvAddBatch`, `x86CheckBatch`) through Lean 4's C compiler (`leanc -O3`)
with streaming `.ixkc` chunk I/O, multi-thread Phase B (`--threads N`), arena
memory telemetry, and per-decl diagnostic failure pinpointing (`--diag`).
-/

open Ix.Experimental.X86

private def readLE32 (bs : ByteArray) (pos : Nat) : UInt32 :=
  let b0 := (bs.get! pos).toUInt32
  let b1 := (bs.get! (pos + 1)).toUInt32
  let b2 := (bs.get! (pos + 2)).toUInt32
  let b3 := (bs.get! (pos + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let chunk ← h.read (USize.ofNat (n - out.size))
    if chunk.isEmpty then
      throw (IO.userError s!"unexpected EOF (wanted {n}, got {out.size})")
    out := out ++ chunk
  return out

private structure ChunkRef where
  idx    : Nat
  offset : Nat
  len    : Nat
  count  : Nat
  deriving Inhabited

/-- Scan an `.ixk1` or `.ixkc` file and return chunk offsets without loading all bytes into RAM. -/
private def indexChunks (path : System.FilePath) : IO (Array ChunkRef × Nat) := do
  let h ← IO.FS.Handle.mk path .read
  let hdr ← readExact h 8
  let magic := readLE32 hdr 0
  if magic == ixk1Magic then
    let cnt := (readLE32 hdr 4).toNat
    let sz ← path.metadata.map (·.byteSize.toNat)
    return (#[{ idx := 0, offset := 0, len := sz, count := cnt }], cnt)
  else if magic == 0x434B5849 then -- "IXKC"
    let nChunks := (readLE32 hdr 4).toNat
    let mut out := Array.emptyWithCapacity nChunks
    let mut totalDecls := 0
    let mut off := 8
    for i in [0:nChunks] do
      let lb ← readExact h 4
      let clen := (readLE32 lb 0).toNat
      let chHdr ← readExact h 8
      let cmagic := readLE32 chHdr 0
      if cmagic != ixk1Magic then
        throw (IO.userError s!"{path}: chunk {i} bad magic {cmagic}")
      let cnt := (readLE32 chHdr 4).toNat
      -- Advance past remaining chunk payload
      if clen > 8 then
        let _ ← readExact h (clen - 8)
      out := out.push { idx := i, offset := off + 4, len := clen, count := cnt }
      totalDecls := totalDecls + cnt
      off := off + 4 + clen
    return (out, totalDecls)
  else
    throw (IO.userError s!"{path}: unknown magic {magic}")

private partial def dumpLevelBrief (d : DualArena) (u : LevelId) (lim : Nat := 12) : String :=
  if lim == 0 then s!"L#{u}"
  else
    let t := d.lvlTag u
    if t == ltagZero then "0"
    else if t == ltagParam then s!"p{d.lvlArg0 u}"
    else if t == ltagSucc then s!"(S {dumpLevelBrief d (d.lvlArg0 u) (lim - 1)})"
    else if t == ltagMax then s!"(max {dumpLevelBrief d (d.lvlArg0 u) (lim - 1)} {dumpLevelBrief d (d.lvlArg1 u) (lim - 1)})"
    else if t == ltagIMax then s!"(imax {dumpLevelBrief d (d.lvlArg0 u) (lim - 1)} {dumpLevelBrief d (d.lvlArg1 u) (lim - 1)})"
    else s!"L?(t={t})"

private partial def dumpExprBrief (d : DualArena) (e : ExprId) (lim : Nat := 3) : String :=
  let t := d.exprTag e
  if lim == 0 then s!"#{e}(t={t})"
  else if t == etagBVar then s!"bv({d.exprArg0 e})"
  else if t == etagFVar then s!"fv({d.exprArg0 e})"
  else if t == etagSort then s!"Sort({d.exprArg0 e}={dumpLevelBrief d (d.exprArg0 e)})"
  else if t == etagConst then s!"c{d.exprArg0 e}[{sliceLen (d.exprArg1 e)}]"
  else if t == etagConst1 then s!"c{d.exprArg0 e}[1:{d.exprArg1 e}]"
  else if t == etagApp then
    s!"({dumpExprBrief d (d.exprArg0 e) (lim - 1)} {dumpExprBrief d (d.exprArg1 e) (lim - 1)})"
  else if t == etagLam then
    s!"(λ:{dumpExprBrief d (d.exprArg0 e) (lim - 1)}. {dumpExprBrief d (d.exprArg1 e) (lim - 1)})"
  else if t == etagForallE then
    s!"(∀:{dumpExprBrief d (d.exprArg0 e) (lim - 1)}. {dumpExprBrief d (d.exprArg1 e) (lim - 1)})"
  else if t == etagLetE then
    let ex := (d.exprArg1 e).toNat
    s!"(let {dumpExprBrief d (d.extra0At ex) (lim - 1)} in {dumpExprBrief d (d.extra1At ex) (lim - 1)})"
  else if t == etagNatLit then s!"nat({d.natAt (d.exprArg0 e).toNat})"
  else if t == etagStrLit then s!"str(len={d.exprArg1 e})"
  else if t == etagProj then
    let ex := (d.exprArg1 e).toNat
    s!"proj(s={d.exprArg0 e},i={d.extra0At ex},{dumpExprBrief d (d.extra1At ex) (lim - 1)})"
  else s!"?(t={t})"

private def dumpConstInfo (env : EnvX) (cid : ConstId) : String :=
  match env.find? cid with
  | none => s!"c{cid}(MISSING)"
  | some ce =>
    s!"c{cid}(k={ce.kind},lps={ce.numLvls},h=({ce.hintKind},{ce.hintHeight}),np={ce.numParams},nf={ce.numFields},rp={ce.rulePrefix},K={ce.isK},E={ce.isEta},U={ce.isUnitLike},nr={ce.rules.size},proj={ce.proj.isSome})"

private def whnfCoreOpt (fuel : Nat) (env : EnvX) (useCache : Bool) (st : CheckState) (depth : Nat)
    (e : ExprId) : CheckState × Option ExprId :=
  let (st1, r) := whnfCore fuel env false useCache st depth e
  (st1, if r != notFound32 then some r else none)

private def unfoldDeltaOneOpt (env : EnvX) (fuel : Nat) (st : CheckState) (e : ExprId) :
    CheckState × Option ExprId :=
  let (st1, r) := unfoldDeltaOne env fuel st e
  (st1, if r != notFound32 then some r else none)

private def inferTypeOpt (fuel : Nat) (env : EnvX) (inferOnly : Bool) (st : CheckState) (depth : Nat)
    (e : ExprId) : CheckState × Option ExprId :=
  let (st1, r) := inferType fuel env inferOnly st depth e
  (st1, if r != notFound32 then some r else none)

private def traceDefEqSteps (env : EnvX) (st0 : CheckState) (depth0 : Nat) (a0 b0 : ExprId) : String := Id.run do
  let mut st := st0
  let mut depth := depth0
  let mut a := a0
  let mut b := b0
  let mut out := ""
  for step in [0:45] do
    let (s1, aw?) := whnfCoreOpt 500 env true st depth a
    let (s2, bw?) := whnfCoreOpt 500 env true s1 depth b
    st := s2
    let aw := aw?.getD a
    let bw := bw?.getD b
    let (fa, argsA) := collectSpineRev st.arena aw
    let (fb, argsB) := collectSpineRev st.arena bw
    let ca := if isConstTag (st.arena.exprTag fa) then s!"c{st.arena.exprArg0 fa}" else s!"t{st.arena.exprTag fa}"
    let cb := if isConstTag (st.arena.exprTag fb) then s!"c{st.arena.exprArg0 fb}" else s!"t{st.arena.exprTag fb}"
    out := out ++ s!"\n    s{step}(d={depth}): {aw}({ca}/{argsA.size}) vs {bw}({cb}/{argsB.size})"
    if step == 19 || step == 39 || step == 55 then
      out := out ++ s!"\n      ARGS_A({argsA.size}):"
      for j in [0:argsA.size] do
        out := out ++ s!" [{j}]={argsA.getD j 0}:{dumpExprBrief st.arena (argsA.getD j 0) 3}"
      out := out ++ s!"\n      ARGS_B({argsB.size}):"
      for j in [0:argsB.size] do
        out := out ++ s!" [{j}]={argsB.getD j 0}:{dumpExprBrief st.arena (argsB.getD j 0) 3}"
    if aw == bw then
      out := out ++ " [EQ]"
      break
    let ta := st.arena.exprTag aw
    let tb := st.arena.exprTag bw
    if ta == etagLam && tb == etagLam then
      let fvl := UInt32.ofNat depth
      let tyA := st.arena.exprArg0 aw
      let tyB := st.arena.exprArg0 bw
      let (sTy, tyOk) := isDefEq 5000 env st depth tyA tyB
      st := sTy
      if tyOk == none then
        out := out ++ " [lamTy=NONE]"
        a := tyA; b := tyB
      else if tyOk == some false then
        out := out ++ " [lamTy=FALSE]"
        break
      else
        let bodyA := st.arena.exprArg1 aw
        let bodyB := st.arena.exprArg1 bw
        let (d0, stb) := st.takeArena
        let (d1, fv) := d0.mkFVar fvl tyB
        let (d2, ba) := inst1Closed d1 500 bodyA fv
        let (d3, bb) := inst1Closed d2 500 bodyB fv
        st := stb.withArena d3
        depth := depth + 1
        a := ba; b := bb
    else if ta == etagForallE && tb == etagForallE then
      let fvl := UInt32.ofNat depth
      let tyA := st.arena.exprArg0 aw
      let tyB := st.arena.exprArg0 bw
      let (sTy, tyOk) := isDefEq 5000 env st depth tyA tyB
      st := sTy
      if tyOk == none then
        out := out ++ " [piTy=NONE]"
        a := tyA; b := tyB
      else if tyOk == some false then
        out := out ++ " [piTy=FALSE]"
        break
      else
        let bodyA := st.arena.exprArg1 aw
        let bodyB := st.arena.exprArg1 bw
        let (d0, stb) := st.takeArena
        let (d1, fv) := d0.mkFVar fvl tyB
        let (d2, ba) := inst1Closed d1 500 bodyA fv
        let (d3, bb) := inst1Closed d2 500 bodyB fv
        st := stb.withArena d3
        depth := depth + 1
        a := ba; b := bb
    else
      let ua := unfoldableHead env st.arena aw
      let ub := unfoldableHead env st.arena bw
      if ua && !ub then
        let (st1, a2?) := unfoldDeltaOneOpt env 500 st aw
        st := st1
        a := a2?.getD aw
      else if !ua && ub then
        let (st1, b2?) := unfoldDeltaOneOpt env 500 st bw
        st := st1
        b := b2?.getD bw
      else if ua && ub then
        let (ka, ha) := headHint env st.arena aw
        let (kb, hb) := headHint env st.arena bw
        if hintLt kb hb ka ha then
          let (st1, a2?) := unfoldDeltaOneOpt env 500 st aw
          st := st1
          a := a2?.getD aw
        else if hintLt ka ha kb hb then
          let (st1, b2?) := unfoldDeltaOneOpt env 500 st bw
          st := st1
          b := b2?.getD bw
        else
          let (st1, a2?) := unfoldDeltaOneOpt env 500 st aw
          let (st2, b2?) := unfoldDeltaOneOpt env 500 st1 bw
          st := st2
          a := a2?.getD aw; b := b2?.getD bw
      else if ta == etagProj && tb == etagProj then
        let exA := (st.arena.exprArg1 aw).toNat
        let exB := (st.arena.exprArg1 bw).toNat
        a := st.arena.extra1At exA
        b := st.arena.extra1At exB
      else if isConstTag (st.arena.exprTag fa) && isConstTag (st.arena.exprTag fb) &&
          st.arena.exprArg0 fa == st.arena.exprArg0 fb && argsA.size == argsB.size then
        let mut found := false
        for j in [0:argsA.size] do
          let aa := argsA.getD j 0
          let bb := argsB.getD j 0
          if aa != bb then
            let (s3, ok?) := isDefEq 5000 env st depth aa bb
            st := s3
            out := out ++ s!" arg[{j}]={ok?}"
            if ok? == none || ok? == some false then
              a := aa; b := bb; found := true; break
        if !found then
          out := out ++ " [ALL-ARGS-TRUE]"
          break
      else
        out := out ++ s!" [STUCK]\n      A={dumpExprBrief st.arena aw 5}\n      B={dumpExprBrief st.arena bw 5}"
        out := out ++ s!"\n      A_head={if isConstTag (st.arena.exprTag fa) then dumpConstInfo env (st.arena.exprArg0 fa) else s!"t{st.arena.exprTag fa}"}"
        out := out ++ s!"\n      B_head={if isConstTag (st.arena.exprTag fb) then dumpConstInfo env (st.arena.exprArg0 fb) else s!"t{st.arena.exprTag fb}"}"
        let npA := notProofFast env st.arena aw
        let npB := notProofFast env st.arena bw
        let (s1, tyA?) := inferTypeOpt 500 env true st depth aw
        let (s2, pA) := match tyA? with
          | some tA => isPropType 500 env s1 depth tA
          | none => (s1, false)
        let (s3, tyB?) := inferTypeOpt 500 env true s2 depth bw
        let (s4, pB) := match tyB? with
          | some tB => isPropType 500 env s3 depth tB
          | none => (s3, false)
        st := s4
        out := out ++ s!"\n      PI: npA={npA} npB={npB} pA={pA} pB={pB} tyA={tyA?} tyB={tyB?}"
        match tyA?, tyB? with
        | some tA, some tB =>
          let (s5, eqTy) := isDefEq 5000 env st depth tA tB
          st := s5
          out := out ++ s!" eqTy={eqTy}\n      tyA_e={dumpExprBrief st.arena tA 5}\n      tyB_e={dumpExprBrief st.arena tB 5}"
          if pA && pB && eqTy != some true then
            a := tA; b := tB
          else break
        | _, _ => break
  return out
private partial def traceInferFail (env : EnvX) (fuel : Nat) (st : CheckState) (depth : Nat)
    (e : ExprId) : String :=
  let d := st.arena
  let t := d.exprTag e
  if t == etagBVar then s!"bvar({d.exprArg0 e}) at depth={depth}"
  else if t == etagFVar then s!"fvar({d.exprArg0 e}) >= depth={depth}"
  else if isConstTag t then
    let cid := d.exprArg0 e
    let nUs := d.constNumLvls e
    match env.find? cid with
    | none => s!"const missing cid={cid}"
    | some ce => s!"const cid={cid} nUs={nUs} expected={ce.numLvls}"
  else if t == etagApp then
    let fn := d.exprArg0 e
    let arg := d.exprArg1 e
    match inferTypeOpt fuel env false st depth fn with
    | (st1, none) => "app.fn -> " ++ traceInferFail env fuel st1 depth fn
    | (st1, some fnTy) =>
      match whnf fuel env st1 depth fnTy with
      | (st2, none) => s!"app.whnf_none fnTy={dumpExprBrief st2.arena fnTy 2}"
      | (st2, some fnTyW) =>
        if st2.arena.exprTag fnTyW != etagForallE then
          s!"app.not_pi fn={dumpExprBrief st2.arena fn 2} fnTyW={dumpExprBrief st2.arena fnTyW 2}"
        else
          let dom := st2.arena.exprArg0 fnTyW
          match inferTypeOpt fuel env false st2 depth arg with
          | (st3, none) => "app.arg -> " ++ traceInferFail env fuel st3 depth arg
          | (st3, some argTy) =>
            match isDefEq fuel env st3 depth argTy dom with
            | (_, some true) => "app.ok?"
            | (st4, some false) =>
              s!"app.defeq_false\n  argTy={dumpExprBrief st4.arena argTy 6}\n  dom={dumpExprBrief st4.arena dom 6}{traceDefEqSteps env st4 depth argTy dom}"
            | (st4, none) =>
              s!"app.defeq_fuel{traceDefEqSteps env st4 depth argTy dom}"
  else if t == etagLam then
    let ty := d.exprArg0 e
    let body := d.exprArg1 e
    match inferTypeOpt fuel env false st depth ty with
    | (s1, none) => "lam.ty -> " ++ traceInferFail env fuel s1 depth ty
    | (s1, some sty) =>
      match ensureSort fuel env s1 depth sty with
      | (s2, none) => s!"lam.ty_not_sort sty={dumpExprBrief s2.arena sty 2}"
      | (s2, some _) =>
        let fvl := UInt32.ofNat depth
        let (d0, s2b) := s2.takeArena
        let (d1, fv) := d0.mkFVar fvl ty
        let (d2, bodyOpen) := inst1Closed d1 fuel body fv
        "lam.body -> " ++ traceInferFail env fuel (s2b.withArena d2) (depth + 1) bodyOpen
  else if t == etagForallE then
    let ty := d.exprArg0 e
    let body := d.exprArg1 e
    match inferTypeOpt fuel env false st depth ty with
    | (s1, none) => "pi.ty -> " ++ traceInferFail env fuel s1 depth ty
    | (s1, some sty) =>
      match ensureSort fuel env s1 depth sty with
      | (s2, none) => s!"pi.ty_not_sort sty={dumpExprBrief s2.arena sty 2}"
      | (s2, some _) =>
        let fvl := UInt32.ofNat depth
        let (d0, s2b) := s2.takeArena
        let (d1, fv) := d0.mkFVar fvl ty
        let (d2, bodyOpen) := inst1Closed d1 fuel body fv
        "pi.body -> " ++ traceInferFail env fuel (s2b.withArena d2) (depth + 1) bodyOpen
  else if t == etagLetE then
    let ex := (d.exprArg1 e).toNat
    let ty := d.exprArg0 e
    let val := d.extra0At ex
    let body := d.extra1At ex
    match inferTypeOpt fuel env false st depth ty with
    | (s1, none) => "let.ty -> " ++ traceInferFail env fuel s1 depth ty
    | (s1, some sty) =>
      match ensureSort fuel env s1 depth sty with
      | (_, none) => s!"let.ty_not_sort"
      | (s2, some _) =>
        match inferTypeOpt fuel env false s2 depth val with
        | (s3, none) => "let.val -> " ++ traceInferFail env fuel s3 depth val
        | (s3, some vty) =>
          match isDefEq fuel env s3 depth vty ty with
          | (s4, some true) =>
            let (d0, s4b) := s4.takeArena
            let (d1, bSub) := inst1Closed d0 fuel body val
            "let.body -> " ++ traceInferFail env fuel (s4b.withArena d1) depth bSub
          | (s4, some false) => s!"let.defeq_false vty={dumpExprBrief s4.arena vty 2} ty={dumpExprBrief s4.arena ty 2}"
          | (_, none) => "let.defeq_fuel"
  else if t == etagProj then
    let scid := d.exprArg0 e
    let ex := (d.exprArg1 e).toNat
    let fidx := (d.extra0At ex).toNat
    let sub := d.extra1At ex
    match inferTypeOpt fuel env false st depth sub with
    | (s1, none) => "proj.sub -> " ++ traceInferFail env fuel s1 depth sub
    | (s1, some subTy) =>
      match whnf fuel env s1 depth subTy with
      | (_, none) => "proj.whnf_none"
      | (s2, some subTyW) =>
        s!"proj.fail scid={scid} fidx={fidx} subTyW={dumpExprBrief s2.arena subTyW 3} hasProj={(env.find? scid).bind (·.proj) |>.isSome}"
  else s!"other tag={t}"

/-- Diagnose why a single declaration failed in `checkDeclX`. -/
private def diagDecl (env : EnvX) (fuel : Nat) (d : DualArena) (decl : DecodedDecl) : String :=
  let ce := decl.entry
  if !isClosedExpr d ce.typeId then "type_not_closed"
  else
    let st0 := CheckState.ofDual d
    match inferTypeOpt fuel env false st0 0 ce.typeId with
    | (_, none) => "type_infer_fail: " ++ traceInferFail env fuel st0 0 ce.typeId
    | (st1, some sty) =>
      match ensureSort fuel env st1 0 sty with
      | (_, none) => "type_not_sort"
      | (st2, some tySort) =>
        if ce.kind == ckindAxiom || ce.kind == ckindInd ||
            ce.kind == ckindCtor || ce.kind == ckindRec then
          "ok"
        else if ce.kind == ckindThm then
          if !levelIsAlwaysZero st2.arena fuel tySort then "thm_not_prop"
          else if !isClosedExpr st2.arena ce.valueId then "val_not_closed"
          else
            match inferTypeOpt fuel env false st2 0 ce.valueId with
            | (_, none) => "val_infer_fail: " ++ traceInferFail env fuel st2 0 ce.valueId
            | (st3, some vty) =>
              match isDefEq fuel env st3 0 vty ce.typeId with
              | (_, some true) => "ok"
              | (st4, some false) => s!"val_defeq_false vty={dumpExprBrief st4.arena vty 2} ty={dumpExprBrief st4.arena ce.typeId 2}"
              | (_, none) => "val_defeq_fuel"
        else if ce.kind == ckindDefn || ce.kind == ckindOpaque then
          if !isClosedExpr st2.arena ce.valueId then "val_not_closed"
          else
            match inferTypeOpt fuel env false st2 0 ce.valueId with
            | (_, none) => "val_infer_fail: " ++ traceInferFail env fuel st2 0 ce.valueId
            | (st3, some vty) =>
              match isDefEq fuel env st3 0 vty ce.typeId with
              | (_, some true) => "ok"
              | (st4, some false) => s!"val_defeq_false vty={dumpExprBrief st4.arena vty 2} ty={dumpExprBrief st4.arena ce.typeId 2}"
              | (_, none) => "val_defeq_fuel"
        else "bad_kind"

private def checkChunkDiag (env : EnvX) (words : Array Nat) (byteLen fuel : Nat)
    (maxReports : Nat) : Nat × Nat × Array (ConstId × UInt8 × String) := Id.run do
  let r0 : WordReader := WordReader.ofWords words byteLen
  let some (magic, r1) := r0.readU32 | return (0, 1, #[(0, 0, "bad_header")])
  if magic != ixk1Magic then return (0, 1, #[(0, 0, "bad_magic")])
  let some (count, r2) := r1.readU32 | return (0, 1, #[(0, 0, "bad_count")])
  let mut r := r2
  let mut okCnt := 0
  let mut failCnt := 0
  let mut reps : Array (ConstId × UInt8 × String) := #[]
  for _ in [0:count.toNat] do
    let d0 := DualArena.ofEnv env
    match decodeLocalDecl r d0 with
    | none =>
      failCnt := failCnt + 1
      if reps.size < maxReports then reps := reps.push (0, 0, "decode_fail")
      break
    | some (r', d1, decl) =>
      r := r'
      if checkDeclX env fuel d1 decl then
        okCnt := okCnt + 1
      else
        failCnt := failCnt + 1
        if reps.size < maxReports then
          let why := diagDecl env fuel d1 decl
          reps := reps.push (decl.cid, decl.entry.kind, why)
  return (okCnt, failCnt, reps)

private def checkChunkDiagIO (env : EnvX) (chunkIdx : Nat) (words : Array Nat)
    (byteLen fuel maxReports : Nat) (onlyCid : Nat := 0) (traceEach : Bool := false) :
    IO (Nat × Nat × Array (ConstId × UInt8 × String)) := do
  let r0 : WordReader := WordReader.ofWords words byteLen
  let some (magic, r1) := r0.readU32 | return (0, 1, #[(0, 0, "bad_header")])
  if magic != ixk1Magic then return (0, 1, #[(0, 0, "bad_magic")])
  let some (count, r2) := r1.readU32 | return (0, 1, #[(0, 0, "bad_count")])
  let mut r := r2
  let mut okCnt := 0
  let mut failCnt := 0
  let mut reps : Array (ConstId × UInt8 × String) := #[]
  for i in [0:count.toNat] do
    let t0 ← IO.monoNanosNow
    let d0 := DualArena.ofEnv env
    match decodeLocalDecl r d0 with
    | none =>
      failCnt := failCnt + 1
      if reps.size < maxReports then reps := reps.push (0, 0, "decode_fail")
      break
    | some (r', d1, decl) =>
      r := r'
      if onlyCid != 0 && decl.cid.toNat != onlyCid then
        continue
      if traceEach then
        IO.println s!"    TRY chunk={chunkIdx} idx={i} cid={decl.cid} kind={decl.entry.kind}"
        (← IO.getStdout).flush
      if onlyCid != 0 then
        IO.println s!"    DECL cid={decl.cid} kind={decl.entry.kind} numLvls={decl.entry.numLvls} ty={dumpExprBrief d1 decl.entry.typeId 4} val={dumpExprBrief d1 decl.entry.valueId 4}"
        (← IO.getStdout).flush
        let st0 := CheckState.ofDual d1
        let (st1, tyOpt) := inferTypeOpt fuel env false st0 0 decl.entry.typeId
        let tA ← IO.monoNanosNow
        IO.println s!"    STEP1_TY ms={Float.ofNat (tA - t0) / 1.0e6} ok={tyOpt.isSome} locE={st1.arena.locExprs.size} locL={st1.arena.locLevels.size} infer={st1.caches.inferC.len} defeq={st1.caches.defeqC.len} lvlLeq={st1.caches.lvlLeqC.len}"
        (← IO.getStdout).flush
        let (st2, valOpt) := inferTypeOpt fuel env false st1 0 decl.entry.valueId
        let tB ← IO.monoNanosNow
        IO.println s!"    STEP2_VAL ms={Float.ofNat (tB - tA) / 1.0e6} ok={valOpt.isSome} locE={st2.arena.locExprs.size} locL={st2.arena.locLevels.size} infer={st2.caches.inferC.len} defeq={st2.caches.defeqC.len} lvlLeq={st2.caches.lvlLeqC.len}"
        (← IO.getStdout).flush
        let (st3, eqOpt) := match valOpt with
          | some vty => isDefEq fuel env st2 0 vty decl.entry.typeId
          | none => (st2, none)
        let tC ← IO.monoNanosNow
        IO.println s!"    STEP3_EQ ms={Float.ofNat (tC - tB) / 1.0e6} eqOk={eqOpt} locE={st3.arena.locExprs.size} locL={st3.arena.locLevels.size} whnfCore={st3.caches.whnfCoreC.len} whnf={st3.caches.whnfC.len} infer={st3.caches.inferC.len} inferIO={st3.caches.inferIOC.len} defeq={st3.caches.defeqC.len} lvlLeq={st3.caches.lvlLeqC.len}"
        (← IO.getStdout).flush
      if checkDeclX env fuel d1 decl then
        let t1 ← IO.monoNanosNow
        let ms := Float.ofNat (t1 - t0) / 1.0e6
        if ms > 100.0 then
          IO.println s!"    SLOW chunk={chunkIdx} idx={i} cid={decl.cid} kind={decl.entry.kind} ok=true ms={ms}"
          (← IO.getStdout).flush
        okCnt := okCnt + 1
      else
        let t1 ← IO.monoNanosNow
        let ms := Float.ofNat (t1 - t0) / 1.0e6
        failCnt := failCnt + 1
        if reps.size < maxReports then
          let why := diagDecl env fuel d1 decl
          IO.println s!"    FAIL chunk={chunkIdx} idx={i} cid={decl.cid} kind={decl.entry.kind} reason={why} ms={ms}"
          (← IO.getStdout).flush
          reps := reps.push (decl.cid, decl.entry.kind, why)
  return (okCnt, failCnt, reps)

private def runEnvMode (envFile : System.FilePath) (reps fuel threads maxChunks onlyCid checkFrom checkTo : Nat)
    (diag : Bool) :
    IO UInt32 := do
  let tIdx0 ← IO.monoNanosNow
  let (refs, totalEnvDecls) ← indexChunks envFile
  let ta0 ← IO.monoNanosNow
  IO.println s!"index_chunks chunks={refs.size} decls={totalEnvDecls} s={Float.ofNat (ta0 - tIdx0) / 1.0e9}"
  (← IO.getStdout).flush
  -- Phase A: stream chunk-by-chunk from disk (low RAM even on 2+ GiB Mathlib.ixkc!)
  let h ← IO.FS.Handle.mk envFile .read
  let hdr ← readExact h 8
  let magic := readLE32 hdr 0
  let mut env := x86EnvEmpty (totalEnvDecls + 128)
  if magic == ixk1Magic then
    let rest ← readExact h (refs[0]!.len - 8)
    let full := hdr ++ rest
    env := x86EnvAddBatch env (packBytesToU32 full.data) full.size
  else
    let envLim := if maxChunks == 0 then refs.size else Nat.min maxChunks refs.size
    for j in [0:envLim] do
      let ref := refs[j]!
      let _ ← readExact h 4
      let raw ← readExact h ref.len
      env := x86EnvAddBatch env (packBytesToU32 raw.data) ref.len
      if ref.idx % 100 == 0 then
        let tNow ← IO.monoNanosNow
        IO.println s!"  phase_a chunk={ref.idx}/{envLim} s={Float.ofNat (tNow - ta0) / 1.0e9} exprs={env.exprs.size} levels={env.levels.size}"
        (← IO.getStdout).flush
  let ta1 ← IO.monoNanosNow
  let wallA := Float.ofNat (ta1 - ta0) / 1.0e9
  let maxShardCap := env.envHc.shards.foldl (fun acc sh => Nat.max acc sh.cap.toNat) 0
  IO.println s!"phase_a_stats env_decls={totalEnvDecls} chunks={refs.size} phase_a_s={wallA} levels={env.levels.size} exprs={env.exprs.size} lvl_slices={env.exprs.lvlSlices.size} extras={env.exprs.extra0.size} nat_pool={env.exprs.natPool.size} str_bytes={env.exprs.strBytes.size} consts={env.consts.size} max_hc_shard_cap={maxShardCap}"
  (← IO.getStdout).flush

  -- Phase B: stream or parallel-worker check
  let tb0 ← IO.monoNanosNow
  let mut totalChecked := 0
  let mut totalFailed := 0
  let mut allReps : Array (ConstId × UInt8 × String) := #[]
  if threads <= 1 then
    for _ in [0:reps] do
      let hb ← IO.FS.Handle.mk envFile .read
      let hdrB ← readExact hb 8
      if magic == ixk1Magic then
        let rest ← readExact hb (refs[0]!.len - 8)
        let full := hdrB ++ rest
        let ws := packBytesToU32 full.data
        if diag then
          let (ok, fl, rs) := checkChunkDiag env ws full.size fuel 30
          totalChecked := totalChecked + ok
          totalFailed := totalFailed + fl
          for x in rs do if allReps.size < 30 then allReps := allReps.push x
        else
          let ok := x86CheckBatch env ws full.size fuel
          if ok != refs[0]!.count then
            IO.eprintln s!"lean check failed: accepted {ok} / {refs[0]!.count}"
            return 1
          totalChecked := totalChecked + ok
      else
        let lim := if maxChunks == 0 then refs.size else Nat.min maxChunks refs.size
        let hi := if checkTo == 0 then lim else Nat.min checkTo lim
        let traceEach := checkTo > checkFrom && checkTo - checkFrom <= 2
        for j in [0:hi] do
          let ref := refs[j]!
          let _ ← readExact hb 4
          let raw ← readExact hb ref.len
          if j < checkFrom then continue
          let ws := packBytesToU32 raw.data
          if diag then
            let tc0 ← IO.monoNanosNow
            let (ok, fl, rs) := ← checkChunkDiagIO env ref.idx ws ref.len fuel 30 onlyCid traceEach
            let tc1 ← IO.monoNanosNow
            totalChecked := totalChecked + ok
            totalFailed := totalFailed + fl
            for x in rs do if allReps.size < 30 then allReps := allReps.push x
            if onlyCid == 0 || ok > 0 || fl > 0 then
              IO.println s!"  phase_b chunk={ref.idx}/{lim} ms={Float.ofNat (tc1 - tc0) / 1.0e6} ok={totalChecked} fail={totalFailed}"
              (← IO.getStdout).flush
          else
            let ok := x86CheckBatch env ws ref.len fuel
            if ok != ref.count then
              IO.eprintln s!"lean check failed in chunk {ref.idx}: accepted {ok} / {ref.count}"
              return 1
            totalChecked := totalChecked + ok
  else
    -- Parallel Phase B: stream in 32-chunk windows with live progress
    let batchSize := threads * 4
    let lim := if maxChunks == 0 then refs.size else Nat.min maxChunks refs.size
    let hi := if checkTo == 0 then lim else Nat.min checkTo lim
    for _ in [0:reps] do
      let hb ← IO.FS.Handle.mk envFile .read
      let hdrB ← readExact hb 8
      let _ := hdrB
      for j in [0:Nat.min checkFrom hi] do
        let ref := refs[j]!
        let _ ← readExact hb 4
        let _ ← readExact hb ref.len
      let mut idx := checkFrom
      while idx < hi do
        let endIdx := Nat.min hi (idx + batchSize)
        let mut window : Array (Array Nat × Nat × Nat × Nat) := Array.emptyWithCapacity (endIdx - idx)
        for j in [idx:endIdx] do
          let ref := refs[j]!
          let _ ← readExact hb 4
          let raw ← readExact hb ref.len
          window := window.push (packBytesToU32 raw.data, ref.len, ref.count, ref.idx)
        -- Shard window across `threads` tasks
        let tasks := (Array.range threads).map fun tid =>
          Task.spawn fun () => Id.run do
            let mut ok := 0
            let mut fl := 0
            let mut rs : Array (ConstId × UInt8 × String) := #[]
            let mut k := tid
            while k < window.size do
              let (ws, blen, cnt, _) := window[k]!
              if diag then
                let (o, f, r) := checkChunkDiag env ws blen fuel 10
                ok := ok + o
                fl := fl + f
                for x in r do if rs.size < 10 then rs := rs.push x
              else
                let o := x86CheckBatch env ws blen fuel
                if o == cnt then ok := ok + o
                else fl := fl + (cnt - o)
              k := k + threads
            return (ok, fl, rs)
        for t in tasks do
          let (o, f, rs) := t.get
          totalChecked := totalChecked + o
          totalFailed := totalFailed + f
          for (cid, kind, why) in rs do
            IO.println s!"    FAIL cid={cid} kind={kind} reason={why}"
            if allReps.size < 30 then allReps := allReps.push (cid, kind, why)
        let tW ← IO.monoNanosNow
        IO.println s!"  phase_b chunks={endIdx}/{refs.size} s={Float.ofNat (tW - tb0) / 1.0e9} ok={totalChecked} fail={totalFailed}"
        (← IO.getStdout).flush
        idx := endIdx

  let tb1 ← IO.monoNanosNow
  let wallB := Float.ofNat (tb1 - tb0) / 1.0e9
  let usPerDecl := if totalChecked > 0 then (wallB * 1.0e6) / Float.ofNat totalChecked else 0.0
  IO.println s!"lean_option_a env_decls={totalEnvDecls} threads={threads} phase_a_s={wallA} checked_decls={totalChecked} failed_decls={totalFailed} phase_b_s={wallB} us_per_decl={usPerDecl}"
  for (cid, kind, why) in allReps do
    IO.println s!"  FAIL cid={cid} kind={kind} reason={why}"
  return if totalFailed == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--selftest", s] =>
    let cid := s.toNat!
    let t0 ← IO.monoNanosNow
    let res := x86SelfTest cid
    if res == 999999999 then IO.println ""
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"lean_selftest case={cid} result={res} wall_ms={ms}"
    pure 0
  | ["--bench-cases"] =>
    let bias := args.length - 1
    let env := mkBasisEnv
    let t0 ← IO.monoNanosNow
    let mut tot : Nat := 0
    for i in [0:1000] do
      if runPolyIdCase env (i + bias != 999999) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case polyId     ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for i in [0:1000] do
      if runFalseCase env (i + bias != 999999) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case falseCase  ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for _ in [0:100] do
      if runDagStressCase env (30 + bias) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case dagChain30 ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for i in [0:1000] do
      let okBytes := encodePolyIdIxk1 (i + bias != 999999)
      let okWords := packBytesToU32 okBytes
      let badBytes := encodePolyIdIxk1 (i + bias == 999999)
      let badWords := packBytesToU32 badBytes
      if x86CheckBatch env okWords okBytes.size 256 == 1 &&
          x86CheckBatch env badWords badBytes.size 256 == 0 then
        tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case ixk1Wire   ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    pure 0
  | ["--bench-selftest", s] =>
    let reps := s.toNat!
    let t0 ← IO.monoNanosNow
    let ok := x86SelfTest (100 + reps)
    if ok == 999999999 then IO.println ""
    let t1 ← IO.monoNanosNow
    let sec := Float.ofNat (t1 - t0) / 1.0e9
    let usPerDecl := if ok > 0 then (sec * 1.0e6) / Float.ofNat ok else 0.0
    IO.println s!"lean_bench_selftest reps={reps} checked_decls={ok} wall_s={sec} us_per_decl={usPerDecl}"
    pure 0
  | "--env" :: envFile :: rest =>
    let rec parse (reps fuel threads maxChunks onlyCid checkFrom checkTo : Nat) (diag : Bool) :
        List String → Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool)
      | [] => some (reps, fuel, threads, maxChunks, onlyCid, checkFrom, checkTo, diag)
      | "--reps" :: r :: xs => parse r.toNat! fuel threads maxChunks onlyCid checkFrom checkTo diag xs
      | "--fuel" :: f :: xs => parse reps f.toNat! threads maxChunks onlyCid checkFrom checkTo diag xs
      | "--threads" :: t :: xs => parse reps fuel t.toNat! maxChunks onlyCid checkFrom checkTo diag xs
      | "--max-chunks" :: c :: xs => parse reps fuel threads c.toNat! onlyCid checkFrom checkTo diag xs
      | "--only-cid" :: c :: xs => parse reps fuel threads maxChunks c.toNat! checkFrom checkTo diag xs
      | "--check-from" :: c :: xs => parse reps fuel threads maxChunks onlyCid c.toNat! checkTo diag xs
      | "--check-to" :: c :: xs => parse reps fuel threads maxChunks onlyCid checkFrom c.toNat! diag xs
      | "--diag" :: xs => parse reps fuel threads maxChunks onlyCid checkFrom checkTo true xs
      | _ => none
    match parse 1 100000 1 0 0 0 0 false rest with
    | some (reps, fuel, threads, maxChunks, onlyCid, checkFrom, checkTo, diag) =>
      runEnvMode (System.FilePath.mk envFile) reps fuel threads maxChunks onlyCid checkFrom checkTo diag
    | none =>
      IO.eprintln "usage: IxckX86LeanBench --env FILE [--reps R] [--fuel F] [--threads T] [--max-chunks C] [--only-cid ID] [--check-from LO] [--check-to HI] [--diag]"
      pure 2
  | _ =>
    IO.eprintln "usage: IxckX86LeanBench (--selftest N | --bench-cases | --bench-selftest REPS | --env FILE [--reps R] [--fuel F] [--threads T] [--diag])"
    pure 2
