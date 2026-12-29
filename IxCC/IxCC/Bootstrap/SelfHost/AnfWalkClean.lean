import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Anf.Walk

/-!
# Clean First-Order ANF Rewriting Walk (`IxCC.Bootstrap.SelfHost.AnfWalkClean`)

100% first-order, closure-free, `StateT`-free, `brecOn`-free drop-in replacement for
`IxCC.Anf.Walk.{pass, branch, walk, after, walkBind, walkJoin, walkJump, walkCase, walkAlts, global}`:
- Concrete `WRes α` return type (no `StateT` / `Except` / `Monad`)
- Concrete 4-constructor `Kont` (no `.cont (Here → Opd → M Exp)` closures)
- Five small non-recursive action decoders (`primPureStep`, `callPureStep`, `appPureStep`,
  `jumpPureStep`, `casePureStep`) keep `walkStep` compact (<3,000 ANF nodes, well under
  `Anf.Inline`'s caller threshold so all `byName` `&&`/`||`/`ite` thunks inline cleanly!).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.AnfWalkClean

open IxCC
open IxCC.Ixon
open IxCC.Anf
open IxCC.Bootstrap.SelfHost.AnfCodec
open IxCC.Anf.Walk (Ent JEnt Fact Here Fires Hole Redirect Cfg Env
  maxFires maxCopy maxWalkWork maxWalkDepth atomsCost bindAtoms dispScanCost pendScan
  known knownHead fold foldArr knownPrim succBle primFact
  select selectIdx identityTail sameArms stripTicks ticks
  redirectArgs fixedAt isDispHead knownClo fieldOpds entsOf atoms maxPendJumps)

private def copyCost (b : Exp) : Nat := expNodesUpToClean maxCopy b

private def betaFires (id : Nat) (fb : Exp) (f : Fires) : Fires :=
  { f with beta := f.beta + 1
           copied := if f.expanded.contains id then f.copied + copyCost fb else f.copied
           expanded := f.expanded.insert id () }

private def onceFires (id : Nat) (b : Exp) (f : Fires) : Fires :=
  { f with joinOnce := f.joinOnce + 1
           copied := if f.expanded.contains id then f.copied + copyCost b else f.copied
           expanded := f.expanded.insert id () }

private def pendFires (l i : Nat) (alt : Exp) (f : Fires) : Fires :=
  let f := { f with caseOfCase := f.caseOfCase + 1 }
  let sel := f.pending.getD l .leaf
  if sel.contains i then { f with copied := f.copied + copyCost alt }
  else { f with pending := f.pending.insert l (sel.insert i ()) }

private def expIsSimple : Exp → Bool
  | .tick _ | .ret _ | .trap => true
  | _ => false

private def stepCost (C : Cfg) (env : Env) (here : Here) (e : Exp) (cap : Nat) : Nat :=
  let lookups := match e with
    | .bind _ b body => atomsCost (bindAtoms b) + (match body with
        | .jump j _ => j
        | _ => 0)
    | .jump j as => atomsCost as + j
    | .case x _ _ => atomsCost [x]
    | .ret a => atomsCost [a]
    | _ => 0
  let census := if C.shrink && !expIsSimple e then
      expNodesUpToClean cap e + here.d + (match e with
        | .bind _ (.call g _) _ => dispScanCost C.prog g
        | .jump j _ => match env.jσ[j]? with
          | some (.mk _ _ _ _ _ b _) | some (.pend _ _ _ b) => expNodesUpToClean cap b
          | none => 0
        | _ => 0)
    else 0
  let redirect := match e, C.redirect with
    | .bind _ (.call _ _) _, some r => r.holes.length
    | _, _ => 0
  1 + lookups + census + redirect

private def pendOk (C : Cfg) (d : Nat) (seed : Src.NatMap (Key.CtorKey × Nat)) (b body : Exp) : Bool :=
  match (stripTicks b).2 with
  | .case (.var 0) alts dflt =>
    match pendScan C.prog.known seed d 0 body with
    | none => false
    | some keys =>
      let sel : List (Option Exp × Nat) := keys.map fun (c, n) =>
        ((select alts dflt c n).map (fun (p : Bool × Exp) => p.2), selectIdx alts c n)
      let counts : Src.NatMap Nat := sel.foldl (fun m (_, i) => m.insert i (m.getD i 0 + 1)) .leaf
      sel.all fun ((alt : Option Exp), (i : Nat)) => match alt with
        | some a => expNodesLeClean a C.caseOfCaseBound || decide (counts.getD i 0 ≤ 1)
        | none => false
  | _ => false

inductive WRes (α : Type) where
  | ok (val : α) (st : Fires)
  | err (msg : String)

/-- First-order continuation replacing `Walk.Kont.cont (Here → Opd → M Exp)`. -/
inductive Kont where
  | ret
  | jump (l : Nat)
  | after (C : Cfg) (env : Env) (body : Exp) (k : Kont)
  | overApp (C : Cfg) (env : Env) (c : V3.LetMode) (rest : List Opd)
      (body : Exp) (k : Kont)

instance : Inhabited Kont := ⟨.ret⟩

private inductive WTask where
  | eval (C : Cfg) (env : Env) (here : Here) (e : Exp) (k : Kont)
  | pass (here : Here) (o : Opd) (k : Kont)
  | emit (C : Cfg) (env : Env) (here : Here) (c : V3.LetMode) (b' : Bind)
      (fact : Option Fact) (body : Exp) (k : Kont)
  | joinBody (C : Cfg) (env : Env) (here : Here) (n : Nat) (r : Bool)
      (b body : Exp) (k : Kont)
  | caseAlts (C : Cfg) (env : Env) (here : Here) (xo : Opd)
      (todo acc : List Alt) (dflt : Option Exp) (k : Kont)

private def chargeNum (delta : Nat) (s : Fires) : WRes Unit :=
  let w := s.work + delta
  if w > maxWalkWork then .err "walk: work budget exhausted"
  else .ok () { s with work := w, steps := s.steps + 1 }

private def chargeWorkNum (delta : Nat) (s : Fires) : WRes Unit :=
  let w := s.work + delta
  if w > maxWalkWork then .err "walk: work budget exhausted"
  else .ok () { s with work := w }

private def descendSt (lvl : Nat) (s : Fires) : WRes Unit :=
  if lvl > maxWalkDepth then .err "walk: depth budget exhausted"
  else .ok () { s with depth := max s.depth lvl }

private def fireSt (s1 : Fires) : WRes Unit :=
  if s1.total > maxFires then .err "walk: rule firing budget exhausted"
  else if s1.copied > maxCopy then .err "walk: copy budget exhausted"
  else .ok () s1

private def resolveSt (env : Env) (a : Atom) (s : Fires) : WRes Opd :=
  match a with
  | .var i =>
    match env.σ[i]? with
    | some (.opd o) => .ok o s
    | some (.fn (some l) ..) => .ok (.lvl l) s
    | some (.inlGlob l ..) => .ok (.lvl l) s
    | some (.fn none ..) => .err s!"walk: inlined local function #{i} escaped"
    | none => .err s!"walk: variable #{i} out of scope"
  | .lit l => .ok (.lit l) s
  | .box => .ok .box s

private def resolveListSt (env : Env) : List Atom → Fires → WRes (List Opd)
  | [], s => .ok [] s
  | a :: as, s =>
    match resolveSt env a s with
    | .err e => .err e
    | .ok o s1 =>
      match resolveListSt env as s1 with
      | .err e => .err e
      | .ok os s2 => .ok (o :: os) s2

private def afterPure (C : Cfg) (env : Env) (body : Exp) (k : Kont) : Kont :=
  match body with
  | .ret (.var 0) => k
  | .jump j [.var 0] =>
    match env.jσ[j]? with
    | some (.mk (some l) ..) => .jump l
    | _ => .after C env body k
  | _ => .after C env body k

private def isMetaKont : Kont → Bool
  | .ret | .jump _ => false
  | .after .. | .overApp .. => true

private def buildPendSeed (K : Lam.Known) (here : Here) (d : Nat) :
    List Ent → Nat → Src.NatMap (Key.CtorKey × Nat) → Src.NatMap (Key.CtorKey × Nat)
  | [], _, m => m
  | ent :: rest, i, m =>
    let m' := match ent with
      | .opd o =>
        match known K here o with
        | some (ck, fs) => m.insert (d - 1 - i) (ck, fs.length)
        | none => m
      | .fn .. | .inlGlob .. => m
    buildPendSeed K here d rest (i + 1) m'

/-! ## Compact Non-Recursive Step Decoders (Keep `walkStep` Small!) -/

private inductive PrimAct where
  | foldSkip (o : Opd)
  | foldBoolCon (key : Key.CtorKey)
  | deadSkip
  | emitBlt (os' : List Opd) (fact : Fact)
  | emitOrig (fact : Fact)

private def decodePrimAct (C : Cfg) (here : Here) (p : Lam.Prim) (os : List Opd)
    (body : Exp) : PrimAct :=
  let K := C.prog.known
  let fact := primFact p os
  if !C.shrink then .emitOrig fact
  else match fold p os with
    | some (.nat n) => .foldSkip (.lit (.nat n))
    | some (.bool v) =>
      match (if v then K.boolTrue else K.boolFalse) with
      | some key => if body.occ 0 == 0 then .foldSkip .box else .foldBoolCon key
      | none => .emitOrig fact
    | none =>
      let arrOrKnown := match foldArr K here.facts p os with
        | some o => some o
        | none => knownPrim here.facts p os here.d
      match arrOrKnown with
      | some o => .foldSkip o
      | none =>
        if body.occ 0 == 0 && !p.mayTrap then .deadSkip
        else match succBle here.facts p os with
          | some os' => .emitBlt os' fact
          | none => .emitOrig fact

private inductive CallAct where
  | err (msg : String)
  | redirect (sp : GlobalId) (os' : List Opd)
  | inline (gdBody : Exp) (os : List Opd)
  | knownDisp (σ' : List Ent) (alt : Exp)
  | emit (g : GlobalId) (os : List Opd)

private def decodeCallAct (C : Cfg) (env : Env) (here : Here)
    (g : GlobalId) (as : List Atom) (os : List Opd) : CallAct :=
  let P := C.prog
  let K := P.known
  let red := match C.redirect with
    | none => none
    | some r =>
      if r.g == g && fixedAt r env.σ.length as then
        match redirectArgs r os with
        | some os' => some (r.spec, os')
        | none => none
      else none
  match red with
  | some (sp, os') => .redirect sp os'
  | none =>
    match P.global? g with
    | none => .err s!"walk: global {g} out of range"
    | some gd =>
      if C.inline.contains g && os.length == gd.ps.length then
        .inline gd.body os
      else
        let kd :=
          if C.shrink && IxCC.Anf.Walk.isDispatchKey gd.key && os.length == gd.ps.length then
            match gd.body, os with
            | .case (.var m) alts dflt, fo :: _ =>
              if decide (m > 0) && m + 1 == gd.ps.length then
                match known K here fo with
                | some (ck, fs) =>
                  match select alts dflt ck fs.length with
                  | some (isAlt, alt) =>
                    some ((if isAlt then entsOf fs.reverse else []) ++ entsOf os.reverse, alt)
                  | none => none
                | none => none
              else none
            | _, _ => none
          else none
        match kd with
        | some (σ', alt) => .knownDisp σ' alt
        | none => .emit g os

private inductive AppAct where
  | err (msg : String)
  | betaSat (σf : List Ent) (n : Nat) (fb : Exp) (id : Nat)
  | betaUnder (σf : List Ent) (n : Nat) (fb : Exp) (id : Nat)
  | inlSat (ps : List V3.BinderMode) (fb : Exp)
  | inlUnder (ps : List V3.BinderMode) (fb : Exp)
  | knownSat (g : GlobalId) (all : List Opd)
  | knownOver (g : GlobalId) (n : Nat) (all : List Opd)
  | deadPap
  | emitPap (fo : Opd) (g : GlobalId) (all : List Opd)
  | emitPlain (fo : Opd)

private def decodeAppAct (C : Cfg) (env : Env) (here : Here)
    (f : Atom) (os : List Opd) (body : Exp) (s : Fires) : AppAct :=
  let local? := match f with
    | .var i =>
      match env.σ[i]? with
      | some (.fn _ σf n fb id) => some (σf, n, fb, id)
      | _ => none
    | _ => none
  match local? with
  | some (σf, n, fb, id) =>
    if os.length ≥ n then .betaSat σf n fb id else .betaUnder σf n fb id
  | none =>
    let inlGlob? := match f with
      | .var i =>
        match env.σ[i]? with
        | some (.inlGlob _ ps fb) => some (ps, fb)
        | _ => none
      | _ => none
    match inlGlob? with
    | some (ps, fb) =>
      if os.length ≥ ps.length then .inlSat ps fb else .inlUnder ps fb
    | none =>
      match resolveSt env f s with
      | .err e => .err e
      | .ok fo _ =>
        match (if C.shrink then knownHead here fo else none) with
        | some (g, as0) =>
          let n := (C.prog.arity? g).getD 0
          let all := as0 ++ os
          if all.length == n then .knownSat g all
          else if all.length > n then .knownOver g n all
          else if C.shrink && body.occ 0 == 0 then .deadPap
          else .emitPap fo g all
        | none => .emitPlain fo

private inductive JumpAct where
  | err (msg : String)
  | inlineOnce (σ' : List Ent) (jσ' : List JEnt) (b : Exp) (id : Nat)
  | inlineSmall (σ' : List Ent) (jσ' : List JEnt) (b : Exp)
  | caseOfCase (m : Nat) (σ' : List Ent) (jσ' : List JEnt) (alt : Exp)
  | pendHit (l idx m : Nat) (σ' : List Ent) (jσ' : List JEnt) (alt : Exp)
  | pendMiss (σ' : List Ent) (jσ' : List JEnt) (b : Exp)
  | emitJump (l : Nat)

private def decodeJumpAct (C : Cfg) (env : Env) (here : Here) (j : Nat)
    (os : List Opd) : JumpAct :=
  match env.jσ[j]? with
  | none => .err s!"walk: join point #{j} out of scope"
  | some (.mk none σj jσj n _ b id) =>
    if os.length == n then .inlineOnce (entsOf os.reverse ++ σj) jσj b id
    else .err s!"walk: jump to join point #{j} with {os.length} arguments"
  | some (.mk (some l) σj jσj n r b _) =>
    let (m, inner) := stripTicks b
    if C.shrink && !r && os.length == n &&
        (expNodesLeClean b C.smallJoin || (n == 1 && b.headOcc 0 1 > 0) ||
          (n == 1 && isDispHead C.prog b && knownClo C.prog.known here os &&
            expNodesLeClean b C.caseOfCaseBound)) then
      .inlineSmall (entsOf os.reverse ++ σj) jσj b
    else
      let hit := if C.shrink && !r && n == 1 then
          match inner, os with
          | .case (.var 0) alts dflt, [o] =>
            match known C.prog.known here o with
            | some (ck, fs) =>
              match select alts dflt ck fs.length with
              | some (isAlt, alt) =>
                if expNodesLeClean alt C.caseOfCaseBound then
                  some ((if isAlt then entsOf fs.reverse else []) ++ .opd o :: σj, alt)
                else none
              | none => none
            | none => none
          | _, _ => none
        else none
      match hit with
      | some (σ', alt) => .caseOfCase m σ' jσj alt
      | none => .emitJump l
  | some (.pend l σj jσj b) =>
    if os.length != 1 then
      .err s!"walk: jump to join point #{j} with {os.length} arguments"
    else
      let (m, inner) := stripTicks b
      let hit := match inner, os with
        | .case (.var 0) alts dflt, [o] =>
          match known C.prog.known here o with
          | some (ck, fs) =>
            match select alts dflt ck fs.length with
            | some (isAlt, alt) =>
              some ((if isAlt then entsOf fs.reverse else []) ++ .opd o :: σj, alt,
                selectIdx alts ck fs.length)
            | none => none
          | none => none
        | _, _ => none
      match hit with
      | some (σ', alt, idx) => .pendHit l idx m σ' jσj alt
      | none => .pendMiss (entsOf os.reverse ++ σj) jσj b

private inductive CaseAct where
  | known (fields : List Ent) (e : Exp)
  | idPass (m : Nat)
  | idJump (m j : Nat)
  | sameArm (e : Exp)
  | emitCase

private def decodeCaseAct (C : Cfg) (here : Here) (xo : Opd)
    (alts : List Alt) (dflt : Option Exp) : CaseAct :=
  let K := C.prog.known
  if !C.shrink then .emitCase
  else
    let sel := match known K here xo with
      | some (ck, fs) =>
        match select alts dflt ck fs.length with
        | some (isAlt, e0) => some ((if isAlt then entsOf fs.reverse else []), e0)
        | none => none
      | none => none
    match sel with
    | some (fields, e0) => .known fields e0
    | none =>
      match (if dflt.isNone then identityTail K alts else none) with
      | some (m, none) => .idPass m
      | some (m, some j) => .idJump m j
      | none =>
        match sameArms alts dflt with
        | some e0 => .sameArm e0
        | none => .emitCase

private def checkPendJoin (C : Cfg) (env : Env) (here : Here) (n : Nat) (r : Bool)
    (b body : Exp) (s : Fires) : WRes Bool :=
  if C.shrink && !r && n == 1 && body.jocc 0 ≤ maxPendJumps then
    let delta := maxPendJumps * expNodesUpToClean (maxWalkWork - s.work) b + env.σ.length
    match chargeWorkNum delta s with
    | .err err => .err err
    | .ok () st1 =>
      let d := env.σ.length
      let seed := buildPendSeed C.prog.known here d env.σ 0 .leaf
      .ok (C.pendForce.getD (pendOk C d seed b body)) st1
  else .ok false s

/-! ## Compact Main Walk Loop (<3,000 ANF Nodes, Single `Nat.rec`, Zero Closures) -/

private def walkStep : Nat → WTask → Fires → WRes Exp
  | 0, _, _ => .err "walk: fuel"
  | fuel + 1, task, s =>
    match task with
    | .pass here o k =>
      match k with
      | .ret => .ok (.ret (o.atom here.d)) s
      | .jump l => .ok (.jump (here.dj - 1 - l) [o.atom here.d]) s
      | .after C env body k' =>
        walkStep fuel (.eval C { env with σ := .opd o :: env.σ } here body k') s
      | .overApp C env c rest body k' =>
        match walkStep fuel (.eval C { env with σ := .opd (.lvl here.d) :: env.σ }
            { here with d := here.d + 1 } body k') s with
        | .err e => .err e
        | .ok e s1 => .ok (.bind c (.app (o.atom here.d) (atoms here.d rest)) e) s1
    | .emit C env here c b' fact body k =>
      let facts := match fact with
        | some f => here.facts.insert here.d f
        | none => here.facts
      match walkStep fuel (.eval C { env with σ := .opd (.lvl here.d) :: env.σ }
          { here with d := here.d + 1, facts } body k) s with
      | .err err => .err err
      | .ok e' st1 => .ok (.bind c b' e') st1
    | .joinBody C env here n r b body k =>
      match checkPendJoin C env here n r b body s with
      | .err err => .err err
      | .ok true st1 =>
        let l := here.dj
        let st2 := { st1 with pending := st1.pending.insert l .leaf }
        match walkStep fuel (.eval C { env with jσ := .pend l env.σ env.jσ b :: env.jσ }
            { here with dj := l + 1 } body k) st2 with
        | .err err => .err err
        | .ok e' st3 => .ok (.join n r .trap e') { st3 with pending := st3.pending.erase l }
      | .ok false st1 =>
        let self := JEnt.mk (some here.dj) env.σ env.jσ n r b 0
        match walkStep fuel (.eval C
            { σ := entsOf (paramOpds here.d n) ++ env.σ, jσ := if r then self :: env.jσ else env.jσ }
            { here with d := here.d + n, dj := if r then here.dj + 1 else here.dj } b k) st1 with
        | .err err => .err err
        | .ok b' st2 =>
          match walkStep fuel (.eval C { env with jσ := self :: env.jσ }
              { here with dj := here.dj + 1 } body k) st2 with
          | .err err => .err err
          | .ok e' st3 => .ok (.join n r b' e') st3
    | .caseAlts C env here xo todo acc dflt k =>
      match todo with
      | [] =>
        match dflt with
        | none => .ok (.case (xo.atom here.d) acc.reverse none) s
        | some e0 =>
          match walkStep fuel (.eval C env here e0 k) s with
          | .err err => .err err
          | .ok d' st1 => .ok (.case (xo.atom here.d) acc.reverse (some d')) st1
      | .mk key n b :: rest =>
        let facts := match xo with
          | .lvl l => here.facts.insert l (.ctor key (fieldOpds here.d n))
          | _ => here.facts
        match walkStep fuel (.eval C { env with σ := entsOf (paramOpds here.d n) ++ env.σ }
            { here with d := here.d + n, facts } b k) s with
        | .err err => .err err
        | .ok b' st1 =>
          walkStep fuel (.caseAlts C env here xo rest (.mk key n b' :: acc) dflt k) st1
    | .eval C env here e k =>
      let delta := stepCost C env here e (maxWalkWork - s.work)
      match chargeNum delta s with
      | .err err => .err err
      | .ok () s1 =>
        match descendSt (here.lvl + 1) s1 with
        | .err err => .err err
        | .ok () s2 =>
          let here := { here with lvl := here.lvl + 1 }
          match e with
          | .trap => .ok .trap s2
          | .tick body =>
            match walkStep fuel (.eval C env here body k) s2 with
            | .err err => .err err
            | .ok e' s3 => .ok (.tick e') s3
          | .ret a =>
            match resolveSt env a s2 with
            | .err err => .err err
            | .ok o s3 => walkStep fuel (.pass here o k) s3
          | .bind c b body =>
            match b with
            | .atom a =>
              match resolveSt env a s2 with
              | .err err => .err err
              | .ok o s3 =>
                if C.shrink then
                  match fireSt { s3 with copy := s3.copy + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd o :: env.σ } here body k) s4
                else walkStep fuel (.emit C env here c (.atom (o.atom here.d)) none body k) s3
            | .con cc as =>
              match resolveListSt env as s2 with
              | .err err => .err err
              | .ok os s3 =>
                if C.shrink && body.occ 0 == 0 then
                  match fireSt { s3 with dead := s3.dead + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s4
                else walkStep fuel (.emit C env here c (.con cc (atoms here.d os)) (some (.ctor cc os)) body k) s3
            | .proj cc i x =>
              match resolveSt env x s2 with
              | .err err => .err err
              | .ok xo s3 =>
                let hit := if C.shrink then
                    match known C.prog.known here xo with
                    | some (c', fs) => if decide (c' = cc) then fs[i]? else none
                    | none => none
                  else none
                match hit with
                | some o =>
                  match fireSt { s3 with projKnown := s3.projKnown + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd o :: env.σ } here body k) s4
                | none =>
                  if C.shrink && body.occ 0 == 0 then
                    match fireSt { s3 with dead := s3.dead + 1 } with
                    | .err err => .err err
                    | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s4
                  else walkStep fuel (.emit C env here c (.proj cc i (xo.atom here.d)) none body k) s3
            | .prim p as =>
              match resolveListSt env as s2 with
              | .err err => .err err
              | .ok os s3 =>
                match decodePrimAct C here p os body with
                | .foldSkip o =>
                  match fireSt { s3 with fold := s3.fold + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd o :: env.σ } here body k) s4
                | .foldBoolCon key =>
                  match fireSt { s3 with fold := s3.fold + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.emit C env here c (.con key []) (some (.ctor key [])) body k) s4
                | .deadSkip =>
                  match fireSt { s3 with dead := s3.dead + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s4
                | .emitBlt os' fact =>
                  match fireSt { s3 with fold := s3.fold + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.emit C env here c (.prim .natBlt (atoms here.d os')) (some fact) body k) s4
                | .emitOrig fact =>
                  walkStep fuel (.emit C env here c (.prim p (atoms here.d os)) (some fact) body k) s3
            | .glob g =>
              match C.prog.global? g with
              | none => .err s!"walk: global {g} out of range"
              | some gd =>
                match gd.ps with
                | [] =>
                  if C.inline.contains g then
                    match fireSt { s2 with inlineCaf := s2.inlineCaf + 1, copied := s2.copied + copyCost gd.body } with
                    | .err err => .err err
                    | .ok () s3 =>
                      let k' := afterPure C env body k
                      match walkStep fuel (.eval { C with inline := [], redirect := none } {} here gd.body k') s3 with
                      | .err err => .err err
                      | .ok e' s4 => .ok (.tick e') s4
                  else walkStep fuel (.emit C env here c (.glob g) none body k) s2
                | _ :: _ =>
                  if C.shrink && body.occ 0 == 0 then
                    match fireSt { s2 with dead := s2.dead + 1 } with
                    | .err err => .err err
                    | .ok () s3 => walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s3
                  else if C.inline.contains g then
                    let facts := here.facts.insert here.d (.glob g)
                    match walkStep fuel (.eval C { env with σ := .inlGlob here.d gd.ps gd.body :: env.σ }
                        { here with d := here.d + 1, facts } body k) s2 with
                    | .err err => .err err
                    | .ok e' s3 => .ok (.bind c (.glob g) e') s3
                  else walkStep fuel (.emit C env here c (.glob g) (some (.glob g)) body k) s2
            | .call g as =>
              match resolveListSt env as s2 with
              | .err err => .err err
              | .ok os s3 =>
                match decodeCallAct C env here g as os with
                | .err err => .err err
                | .redirect sp os' =>
                  match fireSt { s3 with redirect := s3.redirect + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.emit C env here c (.call sp (atoms here.d os')) none body k) s4
                | .inline gdBody os' =>
                  match fireSt { s3 with inline := s3.inline + 1, copied := s3.copied + copyCost gdBody } with
                  | .err err => .err err
                  | .ok () s4 =>
                    let k' := afterPure C env body k
                    match walkStep fuel (.eval { C with inline := [], redirect := none }
                        { σ := entsOf os'.reverse } here gdBody k') s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.tick e') s5
                | .knownDisp σ' alt =>
                  match fireSt { s3 with knownDispatch := s3.knownDispatch + 1, copied := s3.copied + copyCost alt } with
                  | .err err => .err err
                  | .ok () s4 =>
                    let k' := afterPure C env body k
                    match walkStep fuel (.eval { C with inline := [], redirect := none } { σ := σ' } here alt k') s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.tick e') s5
                | .emit g' os' =>
                  walkStep fuel (.emit C env here c (.call g' (atoms here.d os')) none body k) s3
            | .app f as =>
              match resolveListSt env as s2 with
              | .err err => .err err
              | .ok os s3 =>
                match decodeAppAct C env here f os body s3 with
                | .err err => .err err
                | .betaSat σf n fb id =>
                  match fireSt (betaFires id fb s3) with
                  | .err err => .err err
                  | .ok () s4 =>
                    let rest := os.drop n
                    let k' := if rest.isEmpty then afterPure C env body k else .overApp C env c rest body k
                    match walkStep fuel (.eval C { σ := entsOf (os.take n).reverse ++ σf } here fb k') s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.tick e') s5
                | .betaUnder σf n fb id =>
                  match fireSt (betaFires id fb s3) with
                  | .err err => .err err
                  | .ok () s4 =>
                    let m := n - os.length
                    match walkStep fuel (.eval C { σ := entsOf (os ++ fieldOpds here.d m).reverse ++ σf }
                        { here with d := here.d + m, dj := 0 } fb .ret) s4 with
                    | .err err => .err err
                    | .ok fb' s5 =>
                      match walkStep fuel (.eval C { env with σ := .opd (.lvl here.d) :: env.σ }
                          { here with d := here.d + 1 } body k) s5 with
                      | .err err => .err err
                      | .ok e' s6 => .ok (.tick (.bind c (.fn (List.replicate m .many) fb') e')) s6
                | .inlSat ps fb =>
                  let n := ps.length
                  match fireSt { s3 with inline := s3.inline + 1, copied := s3.copied + copyCost fb } with
                  | .err err => .err err
                  | .ok () s4 =>
                    let rest := os.drop n
                    let k' := if rest.isEmpty then afterPure C env body k else .overApp C env c rest body k
                    match walkStep fuel (.eval { C with inline := [], redirect := none }
                        { σ := entsOf (os.take n).reverse } here fb k') s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.tick e') s5
                | .inlUnder ps fb =>
                  let m := ps.length - os.length
                  match fireSt { s3 with inline := s3.inline + 1, copied := s3.copied + copyCost fb } with
                  | .err err => .err err
                  | .ok () s4 =>
                    match walkStep fuel (.eval { C with inline := [], redirect := none }
                        { σ := entsOf (os ++ fieldOpds here.d m).reverse }
                        { here with d := here.d + m, dj := 0 } fb .ret) s4 with
                    | .err err => .err err
                    | .ok fb' s5 =>
                      match walkStep fuel (.eval C { env with σ := .opd (.lvl here.d) :: env.σ }
                          { here with d := here.d + 1 } body k) s5 with
                      | .err err => .err err
                      | .ok e' s6 => .ok (.tick (.bind c (.fn (ps.drop os.length) fb') e')) s6
                | .knownSat g all =>
                  match fireSt { s3 with knownCall := s3.knownCall + 1 } with
                  | .err err => .err err
                  | .ok () s4 => walkStep fuel (.emit C env here c (.call g (atoms here.d all)) none body k) s4
                | .knownOver g n all =>
                  match fireSt { s3 with knownCall := s3.knownCall + 1 } with
                  | .err err => .err err
                  | .ok () s4 =>
                    match walkStep fuel (.eval C { env with σ := .opd (.lvl (here.d + 1)) :: env.σ }
                        { here with d := here.d + 2 } body k) s4 with
                    | .err err => .err err
                    | .ok e' s5 =>
                      .ok (.bind freshLet (.call g (atoms here.d (all.take n)))
                        (.bind c (.app (.var 0) (atoms (here.d + 1) (all.drop n))) e')) s5
                | .deadPap =>
                  match fireSt { s3 with deadPap := s3.deadPap + 1 } with
                  | .err err => .err err
                  | .ok () s4 =>
                    match walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.tick e') s5
                | .emitPap fo g all =>
                  walkStep fuel (.emit C env here c (.app (fo.atom here.d) (atoms here.d os)) (some (.pap g all)) body k) s3
                | .emitPlain fo =>
                  walkStep fuel (.emit C env here c (.app (fo.atom here.d) (atoms here.d os)) none body k) s3
            | .fn ps fb =>
              let n := ps.length
              if C.shrink && body.occ 0 == 0 then
                match fireSt { s2 with dead := s2.dead + 1 } with
                | .err err => .err err
                | .ok () s3 => walkStep fuel (.eval C { env with σ := .opd .box :: env.σ } here body k) s3
              else if C.shrink && body.occ 0 == body.headOcc 0 1 &&
                  (body.occ 0 == 1 ||
                    (expNodesLeClean fb 64 && decide (body.occ 0 * expNodesUpToClean 65 fb ≤ 4096))) then
                let id := s2.ents
                let s3 := { s2 with ents := id + 1 }
                walkStep fuel (.eval C { env with σ := .fn none env.σ n fb id :: env.σ } here body k) s3
              else
                match walkStep fuel (.eval C { σ := entsOf (paramOpds here.d n) ++ env.σ }
                    { here with d := here.d + n, dj := 0 } fb .ret) s2 with
                | .err err => .err err
                | .ok fb' s3 =>
                  let hc := body.headOcc 0 1
                  if C.shrink && decide (hc > 0) && expNodesLeClean fb 64 &&
                      decide (hc * expNodesUpToClean 65 fb ≤ 4096) then
                    let id := s3.ents
                    let s4 := { s3 with ents := id + 1, expanded := s3.expanded.insert id () }
                    match walkStep fuel (.eval C { env with σ := .fn (some here.d) env.σ n fb id :: env.σ }
                        { here with d := here.d + 1 } body k) s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.bind c (.fn ps fb') e') s5
                  else walkStep fuel (.emit C env here c (.fn ps fb') none body k) s3
          | .join n r b body =>
            if C.shrink && !r && body.jocc 0 == 0 then
              match fireSt { s2 with deadJoin := s2.deadJoin + 1 } with
              | .err err => .err err
              | .ok () s3 => walkStep fuel (.eval C { env with jσ := default :: env.jσ } here body k) s3
            else if C.shrink && !r && body.jocc 0 == 1 then
              let id := s2.ents
              let s3 := { s2 with ents := id + 1 }
              walkStep fuel (.eval C { env with jσ := .mk none env.σ env.jσ n false b id :: env.jσ } here body k) s3
            else if isMetaKont k then
              match walkStep fuel (.pass { here with d := here.d + 1 } (.lvl here.d) k) s2 with
              | .err err => .err err
              | .ok jb s3 =>
                match walkStep fuel (.joinBody C env { here with dj := here.dj + 1 } n r b body (.jump here.dj)) s3 with
                | .err err => .err err
                | .ok e' s4 => .ok (.join 1 false jb e') s4
            else walkStep fuel (.joinBody C env here n r b body k) s2
          | .jump j as =>
            match resolveListSt env as s2 with
            | .err err => .err err
            | .ok os s3 =>
              match decodeJumpAct C env here j os with
              | .err err => .err err
              | .inlineOnce σ' jσ' b id =>
                match fireSt (onceFires id b s3) with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C { σ := σ', jσ := jσ' } here b k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (.tick e') s5
              | .inlineSmall σ' jσ' b =>
                match fireSt { s3 with joinSmall := s3.joinSmall + 1, copied := s3.copied + copyCost b } with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C { σ := σ', jσ := jσ' } here b k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (.tick e') s5
              | .caseOfCase m σ' jσ' alt =>
                match fireSt { s3 with caseOfCase := s3.caseOfCase + 1, copied := s3.copied + copyCost alt } with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C { σ := σ', jσ := jσ' } here alt k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (ticks (m + 1) e') s5
              | .pendHit l idx m σ' jσ' alt =>
                match fireSt (pendFires l idx alt s3) with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C { σ := σ', jσ := jσ' } here alt k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (ticks (m + 1) e') s5
              | .pendMiss σ' jσ' b =>
                match fireSt { s3 with pendInline := s3.pendInline + 1, copied := s3.copied + copyCost b } with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C { σ := σ', jσ := jσ' } here b k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (.tick e') s5
              | .emitJump l => .ok (.jump (here.dj - 1 - l) (atoms here.d os)) s3
          | .case x alts dflt =>
            match resolveSt env x s2 with
            | .err err => .err err
            | .ok xo s3 =>
              match decodeCaseAct C here xo alts dflt with
              | .known fields e0 =>
                match fireSt { s3 with caseKnown := s3.caseKnown + 1 } with
                | .err err => .err err
                | .ok () s4 => walkStep fuel (.eval C { env with σ := fields ++ env.σ } here e0 k) s4
              | .idPass m =>
                match fireSt { s3 with caseId := s3.caseId + 1 } with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.pass here xo k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (ticks m e') s5
              | .idJump m j =>
                match fireSt { s3 with caseId := s3.caseId + 1 } with
                | .err err => .err err
                | .ok () s4 =>
                  match walkStep fuel (.eval C env here (.jump j [x]) k) s4 with
                  | .err err => .err err
                  | .ok e' s5 => .ok (ticks m e') s5
              | .sameArm e0 =>
                match fireSt { s3 with sameArms := s3.sameArms + 1 } with
                | .err err => .err err
                | .ok () s4 => walkStep fuel (.eval C env here e0 k) s4
              | .emitCase =>
                let branches := alts.length + (if dflt.isSome then 1 else 0)
                if branches ≥ 2 && isMetaKont k then
                  match walkStep fuel (.pass { here with d := here.d + 1 } (.lvl here.d) k) s3 with
                  | .err err => .err err
                  | .ok jb s4 =>
                    match walkStep fuel (.caseAlts C env { here with dj := here.dj + 1 } xo alts [] dflt (.jump here.dj)) s4 with
                    | .err err => .err err
                    | .ok e' s5 => .ok (.join 1 false jb e') s5
                else walkStep fuel (.caseAlts C env here xo alts [] dflt k) s3

def walkFuel : Nat := IxCC.Anf.Walk.fuel

def walk (C : Cfg) (fuel : Nat) (env : Env) (here : Here) (e : Exp) (k : Kont) (s : Fires) : WRes Exp :=
  walkStep fuel (.eval C env here e k) s

def globalClean (C : Cfg) (gd : GDef) : Except String (GDef × Fires) :=
  let n := gd.ps.length
  match walkStep walkFuel (.eval C { σ := entsOf (paramOpds 0 n) } { d := n, dj := 0, facts := .leaf } gd.body .ret) {} with
  | .err e => .error e
  | .ok body s => .ok ({ gd with body }, s)

def shrinkRoundClean (P : Program) (caseOfCase smallJoin : Nat) (gd : GDef) :
    Except String (GDef × Fires) :=
  if IxCC.Anf.Walk.isDispatchDef gd then .ok (gd, {})
  else globalClean { prog := P, shrink := true, caseOfCaseBound := caseOfCase, smallJoin := smallJoin } gd

private def inlineGlobalsLoop (P : Program) (csMap : Src.NatMap (List GlobalId)) :
    List (GlobalId × GDef) → Nat → Nat → List (GlobalId × GDef) → Fires →
    Except String (List (GlobalId × GDef) × Fires)
  | [], _, _, acc, fires => .ok (acc.reverse, fires)
  | (g, gd) :: rest, usedNodes, usedWork, acc, fires =>
    match csMap.get? g with
    | some cs@(_ :: _) =>
      if usedNodes > maxProgramNodes || usedWork > maxStepWork then
        .error "inline: step budget exhausted"
      else
        match globalClean { prog := P, inline := cs } gd with
        | .error e => .error s!"inline global {g}: {e}"
        | .ok (gd', f) =>
          let n' := expNodesUpToClean (maxGlobalNodes + 1) gd'.body
          let d' := expDepthUpToClean maxDepth maxGlobalNodes gd'.body
          if n' > maxGlobalNodes || d' > maxDepth then
            .error s!"inline global {g}: exceeds node/depth budget"
          else
            inlineGlobalsLoop P csMap rest (usedNodes + n') (usedWork + f.work)
              ((g, gd') :: acc) (fires.add f)
    | _ =>
      inlineGlobalsLoop P csMap rest (usedNodes + expNodesUpToClean (maxGlobalNodes + 1) gd.body)
        usedWork ((g, gd) :: acc) fires

def inlineRoundClean (P : Program) (r : List (GlobalId × List GlobalId)) :
    Except String (Program × Fires) :=
  let csMap := Src.NatMap.ofList r
  match inlineGlobalsLoop P csMap P.globalList 0 0 [] {} with
  | .error e => .error e
  | .ok (gs, f) => .ok ({ P with globals := Src.NatMap.ofList gs }, f)

end IxCC.Bootstrap.SelfHost.AnfWalkClean
