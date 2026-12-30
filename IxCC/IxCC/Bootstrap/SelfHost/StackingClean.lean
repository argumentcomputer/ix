import IxCC.Bootstrap.SelfHost.ValidateClean
import IxCC.Xv.Stacking.Frame
import IxCC.Xv.Stacking.Wrapper
import IxCC.Xv.Stacking.Run
import IxCC.Xv.Semantics
import IxCC.X86.Basic
import IxCC.X86.Layout.Basic

/-!
# Clean First-Order Xv Stacking Without `Std.Format`/`repr`/`mapM` (`IxCC.Bootstrap.SelfHost.StackingClean`)

Self-hostable, zero-`repr`, zero-`List.mapM`, zero-`Except.instMonad` mirror of
`IxCC.Xv.Stacking.Emit` and `IxCC.Xv.Stacking.Run`. Produces bit-for-bit identical
`IxCC.Xv.Stacking.Stacked` values with minimal closure overhead.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StackingClean

open IxCC.Lir (FunId Label)
open IxCC.Xv
open IxCC.Xv.Stacking (NatMap FnCtx FrameLayout Facts ArgRep Stacked Export Placed PlacedExport
  statusOf trapStatus prologue epilogue stackCheck emptyLayout ShrinkWrap shrinkWrap? headerBlocks
  swEntryBlock emitSlowTrampoline exitGroup wrapper wrapperBlocks produce
  exportReps withLayouts extraChanges exportsOf placeExports placeFuncs
  entriesOf groupsOf checkRbp amode rowShape zeroReg resultsOf)

/-- Render a `Stacking.Error` without `repr` (`Std.Format`-free). -/
def errorToString : IxCC.Xv.Stacking.Error → String
  | .layouts e g => s!"stacking: {g} frame layouts for {e} functions"
  | .layout fn => s!"stacking: the frame layout of function {fn} fails its check"
  | .func fn why => s!"stacking: function {fn}: {why}"
  | .export fn why => s!"stacking: the wrapper of function {fn}: {why}"
  | .noEntry => "stacking: main is not a SysV export"
  | .tooLarge n => s!"stacking: {n} blocks"
  | .clobbers fn extra => s!"stacking: function {fn} changes {extra.length} register(s) beyond its declared clobbers"
  | .malformed => "stacking: the emitted program is not well formed"
  | .arity fn => s!"stacking: function {fn} calls, returns or tail-calls with a result count its callee or itself does not declare"

def gpr : Loc → Except String IxCC.X86.GPR
  | .reg r => if Xl.reserved r then .error "reserved register" else .ok r
  | _ => .error "a stack cell where a register is required"

def arg (c : FnCtx) : Loc → Except String IxCC.X86.Arg
  | .reg r =>
    match gpr (.reg r) with
    | .ok g => .ok (.reg g)
    | .error e => .error e
  | l =>
    match c.cell l with
    | .ok m => .ok (.mem m)
    | .error e => .error e

def slotArg (c : FnCtx) : Bound Loc → Except String IxCC.X86.Arg
  | .input s (.r l) =>
    if s.role == .address then .error "a location in an address slot" else arg c l
  | .output _ l | .tied _ l _ => arg c l
  | .input _ (.m a) | .memory _ a =>
    match amode a with
    | .ok m => .ok (.mem m)
    | .error e => .error e
  | .input _ (.i w) => .ok (.imm w)
  | .fixedUse .. | .fixedDef .. | .fixedTied .. => .error "an implicit operand has no slot"

private def slotArgsLoop (c : FnCtx) :
    List (Bound Loc) → List IxCC.X86.Arg → Except String (List IxCC.X86.Arg)
  | [], acc => .ok acc.reverse
  | b :: rest, acc =>
    if Bound.isSlot b then
      match slotArg c b with
      | .error e => .error e
      | .ok x => slotArgsLoop c rest (x :: acc)
    else slotArgsLoop c rest acc

def rowArgs (c : FnCtx) (bs : List (Bound Loc)) : Except String (List IxCC.X86.Arg) :=
  if !bs.all Xl.Bound.placeable then .error "an operand is not placeable"
  else slotArgsLoop c bs []

def bindOp (o : IxCC.X86.Op) (defs : List Loc) (args : List (XArg Loc)) :
    Except String (List (Bound Loc)) :=
  match bindRow o defs args with
  | some bs => .ok bs
  | none => .error "operands do not bind to op"

def move (c : FnCtx) (dst src : Loc) : Except String (List IxCC.X86.Instr) :=
  if dst == src then .ok []
  else match dst, src with
    | .reg d, .reg s =>
      match gpr (.reg d), gpr (.reg s) with
      | .ok gd, .ok gs => .ok [IxCC.X86.Instr.mov .w64 gd (.reg gs)]
      | .error e, _ | _, .error e => .error e
    | .reg d, s =>
      match gpr (.reg d), c.cell s with
      | .ok gd, .ok ms => .ok [IxCC.X86.Instr.load .w64 gd ms]
      | .error e, _ | _, .error e => .error e
    | d, .reg s =>
      match c.cell d, gpr (.reg s) with
      | .ok md, .ok gs => .ok [IxCC.X86.Instr.store .w64 md gs]
      | .error e, _ | _, .error e => .error e
    | _, _ => .error "a move between stack cells"

def chainRows (c : FnCtx) : List (IxCC.X86.Op × List (Bound Loc)) →
    Except String (List (IxCC.X86.Op × List IxCC.X86.Arg))
  | [] => .ok []
  | (o, bs) :: rest =>
    match rowArgs c bs with
    | .error e => .error e
    | .ok xs =>
      if !FnCtx.chainRowFits o bs xs rest.isEmpty then
        .error "chain operands do not fit their rows"
      else match chainRows c rest with
        | .error e => .error e
        | .ok more => .ok ((o, xs) :: more)

def chainZeroes (uses : List Loc) : List Loc → Except String (List IxCC.X86.Instr)
  | [] => .ok []
  | l :: rest =>
    if uses.contains l then .error "a zeroed destination is also a use"
    else match gpr l with
      | .error e => .error e
      | .ok g =>
        match chainZeroes uses rest with
        | .error e => .error e
        | .ok more => .ok (zeroReg g :: more)

def chainCode (c : FnCtx) (bss : List (IxCC.X86.Op × List (Bound Loc))) :
    Except String (List IxCC.X86.Instr) :=
  match chainRows c bss with
  | .error e => .error e
  | .ok rows =>
    if !IxCC.Xv.Stacking.distinctLocs ((bss.flatMap Prod.snd).flatMap Bound.defs) then
      .error "chain definitions are not distinct"
    else
      let uses := (bss.flatMap Prod.snd).flatMap Bound.uses
      let narrow := (((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs
      match chainZeroes uses narrow with
      | .error e => .error e
      | .ok zeroes =>
        match rows with
        | first :: rest => .ok (zeroes ++ [.chain first rest])
        | [] => .error "an empty chain"

private def amodeOpt : Option (Amode Loc) → Except String (Option IxCC.X86.MemAddr)
  | none => .ok none
  | some a =>
    match amode a with
    | .ok m => .ok (some m)
    | .error e => .error e

private def mapOpRows : List (IxCC.X86.Op × List IxCC.X86.Arg) → List IxCC.X86.Instr
  | [] => []
  | (o, xs) :: rest => .op o xs :: mapOpRows rest

/-- Emit one Xl instruction (scalar + vector, first-order). -/
def inst (c : FnCtx) : Inst Loc → Except String (List IxCC.X86.Instr)
  | .op o defs args =>
    match bindOp o defs args with
    | .error e => .error e
    | .ok bs =>
      match rowArgs c bs with
      | .error e => .error e
      | .ok xs =>
        if !(o.linear && (IxCC.X86.desc o).stack == .none && o.argsOk xs && rowShape o bs xs false) then
          .error "op is not a stack-free linear row on these operands"
        else .ok [.op o xs]
  | .fused p pargs q defs cargs =>
    match bindOp p [] pargs with
    | .error e => .error e
    | .ok pb =>
      match bindOp q defs cargs with
      | .error e => .error e
      | .ok qb =>
        match rowArgs c pb, rowArgs c qb with
        | .error e, _ | _, .error e => .error e
        | .ok pxs, .ok qxs =>
          if !(p.argsOk pxs && q.argsOk qxs && rowShape p pb pxs false && rowShape q qb qxs true) then
            .error "fused operands do not fit their rows"
          else
            let uses := (pb ++ qb).flatMap Bound.uses
            let narrow := (qb.filter Bound.narrowOutput).flatMap Bound.defs
            match chainZeroes uses narrow with
            | .error e => .error e
            | .ok zeroes => .ok (zeroes ++ [.fused p pxs q qxs])
  | .chain parts =>
    match bindParts parts with
    | some bss => chainCode c bss
    | none => .error "chain operands do not bind"
  | .move dst src => move c dst src
  | .zero x =>
    match gpr x with
    | .ok g => .ok [zeroReg g]
    | .error e => .error e
  | .vec16 op dst src1 src2 =>
    match amode dst with
    | .error e => .error e
    | .ok md =>
      match amodeOpt src1 with
      | .error e => .error e
      | .ok ms1 =>
        match amodeOpt src2 with
        | .error e => .error e
        | .ok ms2 =>
          match op.emitRows md ms1 ms2 with
          | some rows => .ok (mapOpRows rows)
          | none => .error "vec16 operand arity mismatch"
  | .vec vi =>
    match vi with
    | .vload128 d src =>
      match amode src with
      | .ok m => .ok [.op IxCC.X86.Op.movdquLoad [.xmm d, .mem m.normalize]]
      | .error e => .error e
    | .vstore128 dst s =>
      match amode dst with
      | .ok m => .ok [.op IxCC.X86.Op.movdquStore [.mem m.normalize, .xmm s]]
      | .error e => .error e
    | .vmov d s => .ok [.op IxCC.X86.Op.movdqaRR [.xmm d, .xmm s]]
    | .vzero d => .ok [.op IxCC.X86.Op.pxorRR [.xmm d, .xmm d]]
    | .vbin op d s => .ok [.op op.row [.xmm d, .xmm s]]
    | .vshift op d imm => .ok [.op op.row [.xmm d, .imm (IxCC.X86.signExtend8 imm)]]
    | .vpshufd d s imm => .ok [.op IxCC.X86.Op.pshufdRMI8 [.xmm d, .xmm s, .imm (IxCC.X86.signExtend8 imm)]]
    | .vmovdFromGpr d src =>
      match gpr src with
      | .ok g => .ok [.op IxCC.X86.Op.movdLoad [.xmm d, .reg g]]
      | .error e => .error e
    | .vmovdToGpr dst s =>
      match gpr dst with
      | .ok g => .ok [.op IxCC.X86.Op.movdStore [.reg g, .xmm s]]
      | .error e => .error e
    | .vmovqFromGpr d src =>
      match gpr src with
      | .ok g => .ok [.op IxCC.X86.Op.movqLoad [.xmm d, .reg g]]
      | .error e => .error e
    | .vmovqToGpr dst s =>
      match gpr dst with
      | .ok g => .ok [.op IxCC.X86.Op.movqStore [.reg g, .xmm s]]
      | .error e => .error e
    | .vpmovmskb dst s =>
      match gpr dst with
      | .ok g => .ok [.op IxCC.X86.Op.pmovmskbRM [.reg g, .xmm s]]
      | .error e => .error e
  | .call g args rets =>
    if !(Xl.conventionArgs args && Xl.conventionResults rets) then
      .error "call operands are off the convention"
    else match c.callee g with
      | .error e => .error e
      | .ok (entry, arity) =>
        if args.length != arity then .error s!"call to {g} with {args.length} of {arity} arguments"
        else .ok [.call entry]
  | .externCall id _ _ =>
    .error s!"externCall {id} is not supported in self-hosted pure-Lean stacking"

def edge (c : FnCtx) (e : Edge Loc) : Except String IxCC.X86.BlockId :=
  if !e.args.isEmpty then .error "an edge passes arguments"
  else c.label e.target

def term (c : FnCtx) : Term Loc → Except String (List IxCC.X86.Instr × IxCC.X86.Terminator)
  | .jmp e =>
    match edge c e with
    | .error err => .error err
    | .ok bid => .ok ([], .jump bid)
  | .jcc p pargs defs cond t f =>
    match bindOp p defs pargs with
    | .error e => .error e
    | .ok bs =>
      match rowArgs c bs with
      | .error e => .error e
      | .ok xs =>
        if !(p.argsOk xs && rowShape p bs xs false) then
          .error "branch operands do not fit the producer"
        else match edge c t, edge c f with
          | .error e, _ | _, .error e => .error e
          | .ok bt, .ok bf => .ok ([], .branch p xs cond bt bf)
  | .ret vs =>
    if !Xl.conventionResults vs then .error "results are off the convention"
    else .ok (epilogue c.layout, .ret)
  | .tail g args =>
    if !(args.length ≤ Xl.nArgRegs && Xl.conventionArgs args) then
      .error "tail-call arguments are off the convention or on the stack"
    else match c.callee g with
      | .error e => .error e
      | .ok (entry, arity) =>
        if args.length != arity then .error s!"tail call to {g} with {args.length} of {arity} arguments"
        else .ok (epilogue c.layout, .tailCall entry)
  | .fail r => .ok ([], .jump (c.failBlock (statusOf r)))
  | .trap => .ok ([], .jump (c.failBlock trapStatus))

private def pushList {α : Type} : Array α → List α → Array α
  | acc, [] => acc
  | acc, x :: rest => pushList (acc.push x) rest

private def blockBodyLoop (c : FnCtx) (body : Array (Inst Loc)) :
    Nat → Nat → Array IxCC.X86.Instr → Except String (Array IxCC.X86.Instr)
  | 0, _, acc => .ok acc
  | fuel + 1, k, acc =>
    if h : k < body.size then
      match inst c body[k] with
      | .error e => .error s!"instruction {k}: {e}"
      | .ok is => blockBodyLoop c body fuel (k + 1) (pushList acc is)
    else .ok acc

def block (c : FnCtx) (pre : List IxCC.X86.Instr) (b : Block Loc) : Except String IxCC.X86.Block :=
  if !b.params.isEmpty then .error "a block has parameters"
  else match blockBodyLoop c b.body b.body.size 0 pre.toArray with
    | .error e => .error e
    | .ok ins =>
      match term c b.term with
      | .error e => .error s!"terminator: {e}"
      | .ok (post, t) => .ok { instructions := pushList ins post, terminator := t }

private def emitPfxBlocks (f : Func Loc) (c0 : FnCtx) (sw : ShrinkWrap) :
    List Label → List IxCC.X86.Block → Except String (List IxCC.X86.Block)
  | [], acc => .ok acc.reverse
  | lbl :: rest, acc =>
    match f.blocks[lbl]? with
    | none => .error "shrink-wrap: missing prefix block"
    | some b =>
      match block c0 [] (swEntryBlock b sw) with
      | .error e => .error s!"shrink-wrap entry: {e}"
      | .ok xb => emitPfxBlocks f c0 sw rest (xb :: acc)

private def emitFastBlocks (f : Func Loc) (c0 : FnCtx) :
    List Label → List IxCC.X86.Block → Except String (List IxCC.X86.Block)
  | [], acc => .ok acc.reverse
  | lbl :: rest, acc =>
    match f.blocks[lbl]? with
    | none => .error "shrink-wrap: missing fast block"
    | some b =>
      match block c0 [] b with
      | .error e => .error s!"shrink-wrap fast: {e}"
      | .ok xb => emitFastBlocks f c0 rest (xb :: acc)

def emitHeader (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout)
    (a : Facts) (start : Nat) : Except String (List IxCC.X86.Block) :=
  let chk := FrameLayout.checked a l
  let fail₂ : IxCC.X86.BlockId := UInt32.ofNat (exit + 2 - 1)
  match shrinkWrap? f l a with
  | none => .ok (if chk then [stackCheck l fail₂ (UInt32.ofNat (start + 1))] else [])
  | some sw =>
    let shift := headerBlocks f l a
    let c0 : FnCtx :=
      { layout := emptyLayout, inArgs := 0, labelBase := start, labels := shift, funcs, exit }
    match emitPfxBlocks f c0 sw sw.pfx [] with
    | .error e => .error e
    | .ok pfxBlks =>
      match emitFastBlocks f c0 sw.fastRets [] with
      | .error e => .error e
      | .ok fastBlks =>
        let slowBase := start + sw.pfx.length + sw.fastRets.length
        let slowBlks := (sw.slows.zipIdx.map fun (lbl, k) =>
          emitSlowTrampoline l sw.checked fail₂ (slowBase + k * sw.slowStride)
            (start + shift + lbl)).flatten
        .ok (pfxBlks ++ fastBlks ++ slowBlks)

private def emitBodyLoop (c : FnCtx) (l : FrameLayout) (blocks : Array (Block Loc)) :
    Nat → Nat → List IxCC.X86.Block → Except String (List IxCC.X86.Block)
  | 0, _, acc => .ok acc.reverse
  | fuel + 1, lbl, acc =>
    if h : lbl < blocks.size then
      let pre := if lbl == 0 then prologue l else []
      match block c pre blocks[lbl] with
      | .error e => .error s!"block {lbl}: {e}"
      | .ok xb => emitBodyLoop c l blocks fuel (lbl + 1) (xb :: acc)
    else .ok acc.reverse

def emitFunc (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout)
    (a : Facts) (start : Nat) : Except String (List IxCC.X86.Block) :=
  if f.blocks.size == 0 then .error "no blocks"
  else if a.inArgsUsed > a.inArgs then .error "reads an incoming cell past its parameters"
  else if !f.blocks.toList.all (fun b => !b.term.succs.contains 0) then
    .error "the entry block has a predecessor"
  else
    let shift := headerBlocks f l a
    let c : FnCtx :=
      { layout := l, inArgs := a.inArgs, labelBase := start + shift, labels := f.blocks.size,
        funcs, exit }
    match emitHeader funcs exit f l a start with
    | .error e => .error e
    | .ok header =>
      match emitBodyLoop c l f.blocks f.blocks.size 0 [] with
      | .error e => .error e
      | .ok body => .ok (header ++ body)

def wrapperOfClean (entries : NatMap (Nat × Nat)) (w : PlacedExport) (f : Func Loc) :
    Except IxCC.Xv.Stacking.Error (List IxCC.X86.Block) :=
  if f.results != 1 then .error (.export w.fn "an export returns one value")
  else if w.reps.length != f.params.length then .error (.export w.fn "one representation per parameter")
  else match entries.get? w.fn with
    | none => .error (.export w.fn "no entry")
    | some (entry, _) =>
      match wrapper (UInt32.ofNat entry) (UInt32.ofNat (0 + statusOf .natOverflow - 1)) w.reps w.start with
      | .ok bs => .ok bs
      | .error e => .error (.export w.fn e)

private def emitWrappersLoop (entries : NatMap (Nat × Nat)) :
    List PlacedExport → List (FunId × String × List ArgRep × Func Loc) →
    Array IxCC.X86.Block → Except IxCC.Xv.Stacking.Error (Array IxCC.X86.Block)
  | w :: ws, (_, _, _, f) :: es, acc =>
    match wrapperOfClean entries w f with
    | .error e => .error e
    | .ok bs => emitWrappersLoop entries ws es (pushList acc bs)
  | _, _, acc => .ok acc

private def emitFuncsLoop (entries : NatMap (Nat × Nat)) :
    List Placed → Array IxCC.X86.Block → Except IxCC.Xv.Stacking.Error (Array IxCC.X86.Block)
  | [], acc => .ok acc
  | pl :: rest, acc =>
    match emitFunc entries 0 pl.func pl.layout pl.facts pl.start with
    | .error e => .error (.func pl.fn e)
    | .ok bs => emitFuncsLoop entries rest (pushList acc bs)

/-- Exact first-order membership predicate for `IxCC.X86.Op.rows` (zero `instBEqMnemonic`
closures, O(1) dispatch instead of linear list scan). -/
def inOpRowsClean (o : IxCC.X86.Op) : Bool :=
  match o.mn with
  | .movzx =>
    match o.form, o.w, o.src with
    | .RM, .w32, .w8 | .RM, .w32, .w16 | .RM, .w64, .w8 | .RM, .w64, .w16 => true
    | _, _, _ => false
  | .movsx =>
    match o.form, o.w, o.src with
    | .RM, .w16, .w8 | .RM, .w32, .w8 | .RM, .w64, .w8
    | .RM, .w32, .w16 | .RM, .w64, .w16 => true
    | _, _, _ => false
  | .movsxd =>
    match o.form, o.w, o.src with
    | .RM, .w64, .w32 => true
    | _, _, _ => false
  | .jmp =>
    match o.form, o.w, o.src with
    | .D32, .w8, .w8 | .D32, .w16, .w16 | .D32, .w32, .w32 | .D32, .w64, .w64
    | .D32, .w16, .w8 => true
    | _, _, _ => false
  | mn =>
    if o.src != o.w then false
    else match mn with
      | .add | .or | .and | .sub | .xor | .cmp | .adc | .sbb =>
        match o.form with
        | .MR | .RM | .MI => true
        | .MI8 => o.w != .w8
        | _ => false
      | .mov =>
        match o.form with
        | .MR | .RM | .OI | .MI => true
        | _ => false
      | .lea => o.w == .w64 && o.form == .RM
      | .imul =>
        o.w != .w8 &&
          match o.form with
          | .RM | .RMI8 | .RMI => true
          | _ => false
      | .push | .pop => o.w == .w64 && o.form == .O
      | .call => o.w == .w64 && o.form == .D32
      | .jcc _ => (o.w == .w64 || o.w == .w8) && o.form == .D32
      | .ret => o.w == .w64 && o.form == .ZO
      | .not | .neg => o.form == .M
      | .test => o.form == .MR || o.form == .MI
      | .shl | .shr | .sar | .rol | .ror => o.form == .MI || o.form == .MC
      | .bswap => (o.w == .w32 || o.w == .w64) && o.form == .O
      | .mul | .div | .idiv | .dec => (o.w == .w32 || o.w == .w64) && o.form == .M
      | .setcc _ => o.w == .w8 && o.form == .M
      | .cmovcc _ => o.w != .w8 && o.form == .RM
      | .bsr => o.w == .w64 && o.form == .RM
      | .movdqu | .movq => o.w == .w64 && (o.form == .RM || o.form == .MR)
      | .movd => o.w == .w32 && (o.form == .RM || o.form == .MR)
      | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq | .psubb | .psubd
      | .punpckldq | .punpckhdq | .pcmpeqb | .pcmpeqd | .pshufb
      | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc =>
        o.w == .w64 && o.form == .RM
      | .pslld | .psrld => o.w == .w64 && o.form == .MI8
      | .pshufd | .aeskeygenassist | .pclmulqdq => o.w == .w64 && o.form == .RMI8
      | .pmovmskb => o.w == .w32 && o.form == .RM
      | .popcnt | .adcx | .adox | .lzcnt | .tzcnt =>
        (o.w == .w32 || o.w == .w64) && o.form == .RM
      | .rorx => (o.w == .w32 || o.w == .w64) && o.form == .RMI8
      | .shlx | .shrx | .sarx => (o.w == .w32 || o.w == .w64) && o.form == .RMV
      | .mulx => (o.w == .w32 || o.w == .w64) && o.form == .VRM
      | .cdq => o.w == .w32 && o.form == .ZO
      | .cqo => o.w == .w64 && o.form == .ZO
      | .movzx | .movsx | .movsxd | .jmp => false

private def argsNoMemClean : List IxCC.X86.Arg → Bool
  | [] => true
  | .mem _ :: _ => false
  | _ :: rest => argsNoMemClean rest

private def chainRowsOkClean : List (IxCC.X86.Op × List IxCC.X86.Arg) → Bool
  | [] => true
  | (o, args) :: rest =>
    inOpRowsClean o && !o.control && (IxCC.X86.desc o).stack == .none &&
      o.argsOk args && argsNoMemClean args && chainRowsOkClean rest

private def chainOpsClean : List (IxCC.X86.Op × List IxCC.X86.Arg) → List IxCC.X86.Op
  | [] => []
  | (o, _) :: rest => o :: chainOpsClean rest

private def chainOkClean (parts : List (IxCC.X86.Op × List IxCC.X86.Arg)) : Bool :=
  let len := parts.length
  decide (2 ≤ len) && decide (len ≤ IxCC.X86.maxChain) &&
    chainRowsOkClean parts && IxCC.X86.chainFlagsOk [] (chainOpsClean parts)

private def instrWellFormedClean : IxCC.X86.Instr → Bool
  | .op o args => inOpRowsClean o && o.linear && o.argsOk args
  | .fused producer pargs consumer cargs =>
    inOpRowsClean producer && producer.linear && (IxCC.X86.desc producer).flagsIn.isEmpty &&
      producer.flagsOnly && producer.argsOk pargs &&
      inOpRowsClean consumer && consumer.consumer && consumer.argsOk cargs &&
      IxCC.X86.FusedOk producer consumer
  | .chain first rest => chainOkClean (first :: rest)
  | .unwind source => IxCC.X86.unwindRow.argsOk [.reg .rsp, .mem source]
  | .call _ | .callRuntime _ => true

private def termTargetsValidClean (n : Nat) : IxCC.X86.Terminator → Bool
  | .jump t | .tailCall t => decide (t.toNat < n)
  | .branch _ _ _ t f _ => decide (t.toNat < n) && decide (f.toNat < n)
  | .ret | .externBlob _ => true

private def termWellFormedClean : IxCC.X86.Terminator → Bool
  | .branch producer args condition _ _ _ =>
    inOpRowsClean producer && producer.linear && (IxCC.X86.desc producer).flagsIn.isEmpty &&
      producer.argsOk args && IxCC.X86.FusedOk producer (IxCC.X86.Op.jccRel32 condition)
  | .jump _ | .tailCall _ | .ret => true
  | .externBlob blob => IxCC.Bootstrap.SelfHost.ValidateClean.externBlobWellFormedClean blob

private def instrsValidLoop (ins : Array IxCC.X86.Instr) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < ins.size then
      let okTarget := match ins[i] with
        | .call t => decide (t.toNat < n)
        | _ => true
      if okTarget && instrWellFormedClean ins[i] then
        instrsValidLoop ins n fuel (i + 1)
      else false
    else true

private def blocksWellFormedLoop (blks : Array IxCC.X86.Block) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < blks.size then
      let b := blks[i]
      if decide (b.instructions.size < 2 ^ 32) &&
          instrsValidLoop b.instructions n b.instructions.size 0 &&
          termTargetsValidClean n b.terminator &&
          termWellFormedClean b.terminator then
        blocksWellFormedLoop blks n fuel (i + 1)
      else false
    else true

/-- Exact first-order mirror of `IxCC.X86.Program.wellFormedK` (zero `Op.rows.contains` /
`instBEqMnemonic` closures). -/
def programWellFormedClean (program : IxCC.X86.Program) : Bool :=
  let n := program.blocks.size
  decide (0 < n) && decide (n < 2 ^ 32) && decide (program.entry.toNat < n) &&
    blocksWellFormedLoop program.blocks n n 0

private def clobbersAt (envClobbers : Array (List IxCC.X86.GPR)) (fn : FunId) : List IxCC.X86.GPR :=
  (envClobbers[fn]?).getD IxCC.X86.SysV.callerSaved.toList

private def calleeClobbersLoop (envClobbers : Array (List IxCC.X86.GPR)) :
    List FunId → List IxCC.X86.GPR → List IxCC.X86.GPR
  | [], acc => acc
  | g :: rest, acc => calleeClobbersLoop envClobbers rest (acc ++ clobbersAt envClobbers g)

private def filterNotInGpr (excl : List IxCC.X86.GPR) :
    List IxCC.X86.GPR → List IxCC.X86.GPR
  | [] => []
  | r :: rest =>
    if excl.contains r then filterNotInGpr excl rest else r :: filterNotInGpr excl rest

private def extraChangesArr (p : LProgram) (envClobbers : Array (List IxCC.X86.GPR))
    (f : Func Loc) (fn : FunId) (l : FrameLayout) (a : Facts) : List IxCC.X86.GPR :=
  let own := filterNotInGpr l.saved a.writes
  let chk := if FrameLayout.checked a l then [IxCC.X86.GPR.r11] else []
  let calls := calleeClobbersLoop envClobbers (IxCC.Xv.Stacking.callees f) []
  let may := own ++ chk ++ calls ++ IxCC.Xv.Stacking.tailResults p f
  let clob := clobbersAt envClobbers fn
  let allowed := clob ++ IxCC.Lir.Conv.resultRegs.take f.results
  filterNotInGpr allowed may ++ filterNotInGpr IxCC.X86.SysV.callerSaved.toList clob

private def checkLayoutsLoop :
    List (Func Loc × FunId × FrameLayout × Facts) → Option FunId
  | [] => none
  | (_, fn, l, a) :: rest => if !l.check a then some fn else checkLayoutsLoop rest

private def checkClobbersArrLoop (p : LProgram) (envClobbers : Array (List IxCC.X86.GPR)) :
    List (Func Loc × FunId × FrameLayout × Facts) → Option (FunId × List IxCC.X86.GPR)
  | [] => none
  | (f, fn, l, a) :: rest =>
    let ex := extraChangesArr p envClobbers f fn l a
    if !ex.isEmpty then some (fn, ex) else checkClobbersArrLoop p envClobbers rest

private def arityInstOkClean (p : LProgram) : Inst Loc → Bool
  | .call g _ rets => resultsOf p g == some rets.length
  | .externCall id args rets =>
    match p.externs[id]? with
    | some blob =>
      IxCC.Bootstrap.SelfHost.ValidateClean.externBlobWellFormedClean blob &&
      args.length == blob.arity && rets.length == blob.results
    | none => false
  | _ => true

private def arityInstsLoop (p : LProgram) (body : Array (Inst Loc)) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < body.size then
      if arityInstOkClean p body[i] then arityInstsLoop p body fuel (i + 1) else false
    else true

private def arityBlocksLoop (p : LProgram) (f : Func Loc) (blocks : Array (Block Loc)) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < blocks.size then
      let b := blocks[i]
      let termOk := match b.term with
        | .ret vs => vs.length == f.results
        | .tail g _ => resultsOf p g == some f.results
        | _ => true
      if arityInstsLoop p b.body b.body.size 0 && termOk then
        arityBlocksLoop p f blocks fuel (i + 1)
      else false
    else true

private def aritiesOkClean (p : LProgram) (f : Func Loc) : Bool :=
  arityBlocksLoop p f f.blocks f.blocks.size 0

private def checkAritiesLoop (p : LProgram) :
    List (Func Loc × FunId × FrameLayout × Facts) → Option FunId
  | [] => none
  | (f, fn, _, _) :: rest => if !aritiesOkClean p f then some fn else checkAritiesLoop p rest

private def checkRbpClean (allowRbp : Bool) :
    List (Func Loc × FunId × FrameLayout × Facts) → Except IxCC.Xv.Stacking.Error Unit
  | [] => .ok ()
  | (f, fn, _, _) :: rest =>
    if allowRbp then .ok ()
    else if IxCC.Xv.Stacking.usesRbp f then .error (.func fn "reserved register IxCC.X86.GPR.rbp")
    else checkRbpClean false rest

private def exportsOfArrLoop (reps : Array (Option (List ArgRep))) :
    List (Func Loc × FunId × FrameLayout × Facts) →
    List (FunId × String × List ArgRep × Func Loc) →
    List (FunId × String × List ArgRep × Func Loc)
  | [], acc => acc.reverse
  | (f, fn, _, _) :: rest, acc =>
    match f.conv with
    | .sysvExport s =>
      let rs := ((reps[fn]?).join).getD (List.replicate f.params.length .nat)
      exportsOfArrLoop reps rest ((fn, s, rs, f) :: acc)
    | .internal => exportsOfArrLoop reps rest acc

private def findMainWrapper (main : FunId) : List PlacedExport → Option PlacedExport
  | [] => none
  | w :: rest => if w.fn == main then some w else findMainWrapper main rest

private def toExportsLoop : List PlacedExport → List Export → List Export
  | [], acc => acc.reverse
  | w :: rest, acc => toExportsLoop rest ({ fn := w.fn, symbol := w.symbol, block := w.start } :: acc)

private def finishRun (p : LProgram) (checkedFns : List (Func Loc × FunId × FrameLayout × Facts))
    (exports : List (FunId × String × List ArgRep × Func Loc)) :
    Except IxCC.Xv.Stacking.Error Stacked :=
  let (wrappers, next) := placeExports exports
  let (placed, total) := placeFuncs checkedFns next
  if total ≥ 2 ^ 32 then .error (.tooLarge total)
  else
    let entries := entriesOf placed
    match emitWrappersLoop entries wrappers exports (exitGroup 0).toArray with
    | .error e => .error e
    | .ok blks1 =>
      match emitFuncsLoop entries placed blks1 with
      | .error e => .error e
      | .ok blks2 =>
        match findMainWrapper p.main wrappers with
        | none => .error .noEntry
        | some main =>
          let program : IxCC.X86.Program :=
            { blocks := blks2, entry := UInt32.ofNat main.start }
          if !programWellFormedClean program then .error .malformed
          else .ok {
            program
            shape := { groups := groupsOf wrappers placed, roots := wrappers.map (·.start) }
            exports := toExportsLoop wrappers [] }

/-- Zero-closure array-backed stacking entry point (exact parity with `run`). -/
def runArrays (p : LProgram) (layouts : List FrameLayout)
    (reps : Array (Option (List ArgRep)))
    (envClobbers : Array (List IxCC.X86.GPR)) (allowRbp : Bool) :
    Except IxCC.Xv.Stacking.Error Stacked :=
  if layouts.length != p.funcs.size then .error (.layouts p.funcs.size layouts.length)
  else
    let checkedFns := withLayouts p layouts
    match checkLayoutsLoop checkedFns with
    | some fn => .error (.layout fn)
    | none =>
      match checkClobbersArrLoop p envClobbers checkedFns with
      | some (fn, ex) => .error (.clobbers fn ex)
      | none =>
        match checkAritiesLoop p checkedFns with
        | some fn => .error (.arity fn)
        | none =>
          match checkRbpClean allowRbp checkedFns with
          | .error e => .error e
          | .ok () => finishRun p checkedFns (exportsOfArrLoop reps checkedFns [])

def runArraysStr (p : LProgram) (layouts : List FrameLayout)
    (reps : Array (Option (List ArgRep)))
    (envClobbers : Array (List IxCC.X86.GPR)) (allowRbp : Bool) : Except String Stacked :=
  match runArrays p layouts reps envClobbers allowRbp with
  | .ok s => .ok s
  | .error e => .error (errorToString e)

def run (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep) := fun _ => none)
    (env : Xl.Env := {}) : Except IxCC.Xv.Stacking.Error Stacked :=
  let funcs := p.funcs.toList.zipIdx
  if layouts.length != funcs.length then .error (.layouts funcs.length layouts.length)
  else
    let checkedFns := withLayouts p layouts
    match checkedFns.find? (fun (_, _, l, a) => !l.check a) with
    | some (_, fn, _, _) => .error (.layout fn)
    | none =>
      match checkedFns.find? (fun (f, fn, l, a) => !(extraChanges p env f fn l a).isEmpty) with
      | some (f, fn, l, a) => .error (.clobbers fn (extraChanges p env f fn l a))
      | none =>
        match checkedFns.find? (fun (f, _, _, _) => !aritiesOkClean p f) with
        | some (_, fn, _, _) => .error (.arity fn)
        | none =>
          match checkRbp env checkedFns with
          | .error e => .error e
          | .ok () => finishRun p checkedFns (exportsOf reps checkedFns)

def runStr (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep) := fun _ => none)
    (env : Xl.Env := {}) : Except String Stacked :=
  match run p layouts reps env with
  | .ok s => .ok s
  | .error e => .error (errorToString e)

end IxCC.Bootstrap.SelfHost.StackingClean
