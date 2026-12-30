import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Anf.Syntax
import IxCC.Anf.Budget
import IxCC.Anf.Prune

/-!
# Clean First-Order `Anf` Codec (`IxCC.Bootstrap.SelfHost.AnfCodec`)

Lossless binary encoder/decoder for `AnfOut` (Stage 3 `StageAnfOpt` → Stage 4 `StageDefunFir`).
Zero `StateT`, zero `repr`, zero `partial`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.AnfCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Anf

structure AnfOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  names        : List String
  nUser        : Nat
  decl         : List Nat
  natEntries   : List IxCC.Lam.Prim
  natDiags     : List (Option IxCC.Lam.Prim × String)
  anf          : IxCC.Anf.Program
  deriving Inhabited

private def wAtom (w : WBuf) : Atom → WBuf
  | .var i => wNat64 (w.push 0) i
  | .lit l => wLit (w.push 1) l
  | .box => w.push 2

private def rAtom (b : ByteArray) (off : Nat) : RRes Atom :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.var i) o1
  | .ok 1 o => match rLit b o with | .err e => .err e | .ok l o1 => .ok (.lit l) o1
  | .ok 2 o => .ok .box o
  | .ok t _ => .err s!"anf: bad atom tag {t}"

private def expIsTrap : Exp → Bool
  | .trap => true
  | _ => false

mutual

private def wBind (w : WBuf) : Bind → WBuf
  | .atom a => wAtom (w.push 0) a
  | .con c as => wList wAtom (wCtorKey (w.push 1) c) as
  | .proj c i x => wAtom (wNat64 (wCtorKey (w.push 2) c) i) x
  | .prim p as => wList wAtom (wPrim (w.push 3) p) as
  | .glob g => wNat64 (w.push 4) g
  | .call g as => wList wAtom (wNat64 (w.push 5) g) as
  | .app f as => wList wAtom (wAtom (w.push 6) f) as
  | .fn ps body => wExp (wList wBinderMode (w.push 7) ps) body

private def wExp (w : WBuf) (e : Exp) : WBuf :=
  if expIsTrap e then w.push 6
  else
    match e with
    | .bind c bd e => wExp (wBind (wLetMode (w.push 0) c) bd) e
    | .join ar rec b e => wExp (wExp (wBool (wNat64 (w.push 1) ar) rec) b) e
    | .jump j as => wList wAtom (wNat64 (w.push 2) j) as
    | .case x alts d =>
      let w := wAltElems (wNat64 (wAtom (w.push 3) x) alts.length) alts
      match d with
      | none => w.push 0
      | some de => wExp (w.push 1) de
    | .ret a => wAtom (w.push 4) a
    | .tick e => wExp (w.push 5) e
    | .trap => w

private def wAltElems (w : WBuf) : List Alt → WBuf
  | [] => w
  | .mk k ar body :: rest => wAltElems (wExp (wNat64 (wCtorKey w k) ar) body) rest

end

mutual

private def rBind (b : ByteArray) (keyFuel : Nat) : Nat → Nat → RRes Bind
  | 0, _ => .err "anf: bind fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rAtom b o with | .err e => .err e | .ok a o1 => .ok (.atom a) o1
    | .ok 1 o =>
      match rCtorKey b keyFuel o with
      | .err e => .err e
      | .ok c o1 => match rList rAtom b o1 with | .err e => .err e | .ok as o2 => .ok (.con c as) o2
    | .ok 2 o =>
      match rCtorKey b keyFuel o with
      | .err e => .err e
      | .ok c o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok i o2 => match rAtom b o2 with | .err e => .err e | .ok x o3 => .ok (.proj c i x) o3
    | .ok 3 o =>
      match rPrim b o with
      | .err e => .err e
      | .ok p o1 => match rList rAtom b o1 with | .err e => .err e | .ok as o2 => .ok (.prim p as) o2
    | .ok 4 o => match rNat64 b o with | .err e => .err e | .ok g o1 => .ok (.glob g) o1
    | .ok 5 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok g o1 => match rList rAtom b o1 with | .err e => .err e | .ok as o2 => .ok (.call g as) o2
    | .ok 6 o =>
      match rAtom b o with
      | .err e => .err e
      | .ok f o1 => match rList rAtom b o1 with | .err e => .err e | .ok as o2 => .ok (.app f as) o2
    | .ok 7 o =>
      match rList rBinderMode b o with
      | .err e => .err e
      | .ok ps o1 => match rExp b keyFuel fuel o1 with | .err e => .err e | .ok bd o2 => .ok (.fn ps bd) o2
    | .ok t _ => .err s!"anf: bad bind tag {t}"

private def rExp (b : ByteArray) (keyFuel : Nat) : Nat → Nat → RRes Exp
  | 0, _ => .err "anf: exp fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o =>
      match rLetMode b o with
      | .err e => .err e
      | .ok c o1 =>
        match rBind b keyFuel fuel o1 with
        | .err e => .err e
        | .ok bd o2 => match rExp b keyFuel fuel o2 with | .err e => .err e | .ok e o3 => .ok (.bind c bd e) o3
    | .ok 1 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok ar o1 =>
        match rBool b o1 with
        | .err e => .err e
        | .ok rec o2 =>
          match rExp b keyFuel fuel o2 with
          | .err e => .err e
          | .ok eb o3 => match rExp b keyFuel fuel o3 with | .err e => .err e | .ok e o4 => .ok (.join ar rec eb e) o4
    | .ok 2 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok j o1 => match rList rAtom b o1 with | .err e => .err e | .ok as o2 => .ok (.jump j as) o2
    | .ok 3 o =>
      match rAtom b o with
      | .err e => .err e
      | .ok x o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok na o2 =>
          match rAltElems b keyFuel fuel na o2 [] with
          | .err e => .err e
          | .ok alts o3 =>
            match rU8 b o3 with
            | .err e => .err e
            | .ok 0 o4 => .ok (.case x alts none) o4
            | .ok 1 o4 =>
              match rExp b keyFuel fuel o4 with | .err e => .err e | .ok de o5 => .ok (.case x alts (some de)) o5
            | .ok t _ => .err s!"anf: bad case dflt tag {t}"
    | .ok 4 o => match rAtom b o with | .err e => .err e | .ok a o1 => .ok (.ret a) o1
    | .ok 5 o => match rExp b keyFuel fuel o with | .err e => .err e | .ok e o1 => .ok (.tick e) o1
    | .ok 6 o => .ok .trap o
    | .ok t _ => .err s!"anf: bad exp tag {t}"

private def rAltElems (b : ByteArray) (keyFuel : Nat) :
    Nat → Nat → Nat → List Alt → RRes (List Alt)
  | _, 0, off, acc => .ok acc.reverse off
  | 0, _ + 1, _, _ => .err "anf: alt fuel"
  | fuel + 1, n + 1, off, acc =>
    match rCtorKey b keyFuel off with
    | .err e => .err e
    | .ok ck o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok ar o2 =>
        match rExp b keyFuel fuel o2 with
        | .err e => .err e
        | .ok body o3 => rAltElems b keyFuel fuel n o3 (.mk ck ar body :: acc)

end

private def wGDefPair (w : WBuf) (p : GlobalId × GDef) : WBuf :=
  wExp (wResultMode (wList wBinderMode (wGKey (wNat64 w p.1) p.2.key) p.2.ps) p.2.result) p.2.body

private def rGDefPair (b : ByteArray) (keyFuel expFuel : Nat) (off : Nat) : RRes (GlobalId × GDef) :=
  match rNat64 b off with
  | .err e => .err e | .ok g o1 => match rGKey b keyFuel o1 with
  | .err e => .err e | .ok key o2 => match rList rBinderMode b o2 with
  | .err e => .err e | .ok ps o3 => match rResultMode b o3 with
  | .err e => .err e | .ok result o4 => match rExp b keyFuel expFuel o4 with
  | .err e => .err e | .ok body o5 => .ok (g, { key, ps, result, body }) o5

private def wDiag (w : WBuf) (d : Option IxCC.Lam.Prim × String) : WBuf :=
  wString (wOption wPrim w d.1) d.2

private def rDiag (b : ByteArray) (off : Nat) : RRes (Option IxCC.Lam.Prim × String) :=
  match rOption rPrim b off with
  | .err e => .err e
  | .ok op? o1 => match rString b o1 with | .err e => .err e | .ok msg o2 => .ok (op?, msg) o2

def encodeAnfOut (o : AnfOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wList wString w o.names
  let w := wNat64 w o.nUser
  let w := wList wNat64 w o.decl
  let w := wList wPrim w o.natEntries
  let w := wList wDiag w o.natDiags
  let w := wList wGDefPair w o.anf.globalList
  let w := wNat64 w o.anf.size
  let w := wList wNat64 w o.anf.roots
  let w := wList wLamCtorInfo w o.anf.ctors
  wLamKnown w o.anf.known

def decodeAnfOut (b : ByteArray) : Except String AnfOut :=
  let keyFuel := 256
  let expFuel := b.size + 64
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rBytes b o3 with
  | .err e => .error e | .ok rootAddr o4 => match rNat64 b o4 with
  | .err e => .error e | .ok reachedCount o5 => match rList rString b o5 with
  | .err e => .error e | .ok names o6 => match rNat64 b o6 with
  | .err e => .error e | .ok nUser o7 => match rList rNat64 b o7 with
  | .err e => .error e | .ok decl o8 => match rList rPrim b o8 with
  | .err e => .error e | .ok natEntries o9 => match rList rDiag b o9 with
  | .err e => .error e | .ok natDiags o10 => match rList (rGDefPair · keyFuel expFuel ·) b o10 with
  | .err e => .error e | .ok gs o11 => match rNat64 b o11 with
  | .err e => .error e | .ok size o12 => match rList rNat64 b o12 with
  | .err e => .error e | .ok roots o13 => match rList (rLamCtorInfo · keyFuel ·) b o13 with
  | .err e => .error e | .ok ctors o14 => match rLamKnown b keyFuel o14 with
  | .err e => .error e | .ok known o15 =>
    if o15 != b.size then .error s!"anf: trailing bytes ({b.size - o15})"
    else
      let anf : IxCC.Anf.Program := { globals := IxCC.Src.NatMap.ofList gs, size, roots, ctors, known }
      .ok { cmd, flags, packTail, rootAddr, reachedCount, names, nUser, decl, natEntries, natDiags, anf }

def cellsBackCap : Nat := 1 <<< 31

/-! ## Strict-Safe Worklist Budget Counters

`IxCC.Anf.Exp` is a nested inductive (`nmot > 1`), so `Exp.casesOn` stays on `δ` (strict
application of 0-arity arms such as `.trap`). Every worklist loop below performs the single
recursive call OUTSIDE `match e` so `.trap` never triggers exponential recursive calls. -/

private def expCountStep (e : Exp) (todo : List Exp) : List Exp × Nat :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn _ fb => (fb :: body :: todo, 2)
    | .con _ as | .prim _ as | .call _ as | .app _ as => (body :: todo, as.length + 2)
    | .atom _ | .glob _ | .proj .. => (body :: todo, 2)
  | .join _ _ b body => (b :: body :: todo, 1)
  | .jump _ as => (todo, as.length + 1)
  | .case _ alts d => (alts.map Alt.body ++ d.toList ++ todo, 1)
  | .ret _ | .trap => (todo, 1)
  | .tick body => (body :: todo, 1)

private def expCountUpToLoop (cap : Nat) : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    if acc > cap then acc
    else
      let (todo', delta) := expCountStep e todo
      expCountUpToLoop cap fuel todo' (acc + delta)

def expNodesUpToClean (cap : Nat) (e : Exp) : Nat :=
  min (expCountUpToLoop cap (cap + 2) [e] 0) (cap + 1)

def expNodesLeClean (e : Exp) (cap : Nat) : Bool :=
  expNodesUpToClean cap e ≤ cap

private def expNonTickStep (e : Exp) (todo : List Exp) : List Exp × Nat :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn _ fb => (fb :: body :: todo, 2)
    | .con _ as | .prim _ as | .call _ as | .app _ as => (body :: todo, as.length + 2)
    | .atom _ | .glob _ | .proj .. => (body :: todo, 2)
  | .join _ _ b body => (b :: body :: todo, 1)
  | .jump _ as => (todo, as.length + 1)
  | .case _ alts d => (alts.map Alt.body ++ d.toList ++ todo, 1)
  | .ret _ | .trap => (todo, 1)
  | .tick body => (body :: todo, 0)

private def expNonTickLoop (cap : Nat) : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    if acc > cap then acc
    else
      let (todo', delta) := expNonTickStep e todo
      expNonTickLoop cap fuel todo' (acc + delta)

def expNonTickNodesLeClean (e : Exp) (cap : Nat) : Bool :=
  expNonTickLoop cap (IxCC.Anf.maxGlobalNodes + 2) [e] 0 ≤ cap

private def expDepthStep (e : Exp) (d : Nat) (todo : List (Exp × Nat)) : List (Exp × Nat) :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn _ fb => (fb, d + 1) :: (body, d + 1) :: todo
    | _ => (body, d + 1) :: todo
  | .join _ _ b body => (b, d + 1) :: (body, d + 1) :: todo
  | .case _ alts dflt =>
    (alts.map fun a => (a.body, d + 1)) ++ (dflt.toList.map (·, d + 1)) ++ todo
  | .tick body => (body, d + 1) :: todo
  | .jump .. | .ret _ | .trap => todo

private def expDepthGoLoop (cap : Nat) : Nat → List (Exp × Nat) → Nat → Nat
  | 0, _, _ => cap + 1
  | _, [], acc => acc
  | fuel + 1, (e, d) :: todo, acc =>
    if acc > cap then acc
    else expDepthGoLoop cap fuel (expDepthStep e d todo) (max acc d)

def expDepthUpToClean (cap nodes : Nat) (e : Exp) : Nat :=
  min (expDepthGoLoop cap (nodes + 1) [(e, 1)] 0) (cap + 1)

private def expCaseWorkStep (e : Exp) (todo : List Exp) : List Exp × Nat :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn _ fb => (fb :: body :: todo, 0)
    | _ => (body :: todo, 0)
  | .join _ _ b body => (b :: body :: todo, 0)
  | .case _ alts d => (alts.map Alt.body ++ d.toList ++ todo, alts.length * alts.length)
  | .tick body => (body :: todo, 0)
  | .jump .. | .ret _ | .trap => (todo, 0)

private def expCaseWorkLoop : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    let (todo', delta) := expCaseWorkStep e todo
    expCaseWorkLoop fuel todo' (acc + delta)

def backWorkClean (P : IxCC.Anf.Program) : Nat :=
  P.globalList.foldl (fun acc (_, gd) =>
    let n := expNodesUpToClean IxCC.Anf.maxGlobalNodes gd.body
    acc + n * n + (n + expCaseWorkLoop (n + 1) [gd.body] 0) * (P.ctors.length + 1)) 0

private def programNodesUpToClean : List (GlobalId × GDef) → Nat → Nat
  | [], used => used
  | (_, gd) :: rest, used =>
    let used := used + expNodesUpToClean (IxCC.Anf.maxProgramNodes - used) gd.body
    if used > IxCC.Anf.maxProgramNodes then used else programNodesUpToClean rest used

def checkSizesClean (P : IxCC.Anf.Program) : Except String IxCC.Anf.Program :=
  if !(P.globalList.all (fun (_, gd) => expNodesLeClean gd.body IxCC.Anf.maxGlobalNodes) &&
      programNodesUpToClean P.globalList 0 ≤ IxCC.Anf.maxProgramNodes) then
    .error "middle end: a global or the program exceeds the node budget"
  else if !(P.globalList.all fun (_, gd) =>
      expDepthUpToClean IxCC.Anf.maxDepth IxCC.Anf.maxGlobalNodes gd.body ≤ IxCC.Anf.maxDepth) then
    .error "middle end: a global exceeds the depth budget"
  else .ok P

def checkGlobalNodesClean (P : IxCC.Anf.Program) (cap : Nat := IxCC.Anf.maxBackWork) :
    Except String IxCC.Anf.Program :=
  match checkSizesClean P with
  | .error e => .error e
  | .ok Q =>
    if backWorkClean Q > cap then
      .error "middle end: the program exceeds the back end's work budget"
    else .ok Q

def checkReachableClean (P : IxCC.Anf.Program) (cap : Nat := IxCC.Anf.maxBackWork) :
    Except String IxCC.Anf.Program :=
  match checkSizesClean P with
  | .error e => .error e
  | .ok P1 =>
    let Q := IxCC.Anf.Prune.run P1
    if backWorkClean Q > cap then
      .error "middle end: the program exceeds the back end's work budget"
    else .ok Q

end IxCC.Bootstrap.SelfHost.AnfCodec
