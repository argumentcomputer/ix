import IxCC.Lam.Erase.Term
import IxCC.Lam.Erase.ProgWF

/-!
# Clean First-Order `Src → Lam` Erasure (`IxCC.Bootstrap.SelfHost.EraseClean`)

Self-hostable, zero-`StateT`, zero-`Rec`-closure, zero-`List.mapM` mirror of
`IxCC.Lam.Erase.run` and `IxCC.Lam.Erase.Term`.

Replaces `StateT St (Except EraseError)`, higher-order `rec : Cx → Src.Term → M Term`,
and monadic `List.mapM` / `List.filterMapM` with direct `fuel`-indexed structural
recursion returning a concrete `ERes α` value (`ok val st | err msg`), eliminating
the ~950 P8 closure keys (`StateT.instMonad` + `List.mapM.loop` + `term._f`) while
producing bit-for-bit identical `IxCC.Lam.Program`s.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.EraseClean

open IxCC.Src
open IxCC.Src.Relevance
open IxCC.Lam
open IxCC.Lam.Erase (St Cx Ref letC wrapLets peelUpTo minorSig hasName unboxFields
  arrayPrimTerm strTerm valTerm headArity headReads lazyModes irrExceptB eraseValWith)

private inductive ERes (α : Type) where
  | ok (val : α) (st : St)
  | err (msg : String)

private def errAt {α : Type} (code msg : String) (const : Option CId := none) : ERes α :=
  match const with
  | some c => .err s!"erase ({code}) at {c}: {msg}"
  | none => .err s!"erase ({code}): {msg}"

private def globalId (key : IxCC.Key.GKey) (s : St) : GlobalId × St :=
  let bucket := (s.ids.get? key.bucket).getD []
  match bucket.lookup key with
  | some g => (g, s)
  | none =>
      let g := s.next
      (g, { s with
        ids := s.ids.insert key.bucket ((key, g) :: bucket)
        next := g + 1
        back := (key, g) :: s.back })

private def registerCtor (c : CId) (tag arity : Nat) (s : St) : ERes Unit :=
  match s.ctors.get? c with
  | some info =>
      if info.tag == tag && info.arity == arity then .ok () s
      else errAt "erase-ctor-layout"
        s!"constructor {c} needs {arity} kept fields (tag {tag}), already {info.arity} (tag {info.tag})"
        (some c)
  | none =>
      .ok () { s with
        ctors := s.ctors.insert c { key := .src c, tag, arity }
        ctorOrder := c :: s.ctorOrder }

private def registerOneCtor (I : Erase.Input) (c? : Option CId) (arity : Nat) (s : St) :
    ERes Unit :=
  match c? with
  | none => .ok () s
  | some c =>
      match I.decl? c with
      | some (.ctor _ _ _ cidx _ _ _) => registerCtor c cidx arity s
      | _ => .ok () s

private def registerBool (I : Erase.Input) (s : St) : ERes Unit :=
  match registerOneCtor I I.known.boolFalse 0 s with
  | .err e => .err e
  | .ok () s1 => registerOneCtor I I.known.boolTrue 0 s1

private def ctorCheck (I : Erase.Input) (c : CId) (wantIdx wantNp wantNf : Nat) : Option CId :=
  match I.decl? c with
  | some (.ctor _ _ ind cidx np nf _) =>
    if cidx == wantIdx && np == wantNp && nf == wantNf then some ind else none
  | _ => none

private def optNe (o : Option CId) (c : CId) : Bool :=
  match o with
  | some x => x != c
  | none => true

private def arrayPinsOkClean (I : Erase.Input) : Bool :=
  match I.known.arrayMk with
  | none => false
  | some cMk =>
    match I.known.listNil with
    | none => false
    | some cNil =>
      match I.known.listCons with
      | none => false
      | some cCons =>
        match I.known.boolFalse with
        | none => false
        | some bf =>
          match I.known.boolTrue with
          | none => false
          | some bt =>
            match ctorCheck I cMk 0 1 1 with
            | none => false
            | some indArr =>
              match ctorCheck I cNil 0 1 0 with
              | none => false
              | some indList =>
                match ctorCheck I cCons 1 1 2 with
                | none => false
                | some indList' =>
                  if (ctorCheck I bf 0 0 0).isNone then false
                  else if (ctorCheck I bt 1 0 0).isNone then false
                  else if indList != indList' then false
                  else if I.ctorsOf indArr != [cMk] then false
                  else if (I.unbox? indArr []).isSome then false
                  else if (I.unbox? indList []).isSome then false
                  else if !I.kept cMk [] 0 then false
                  else if !I.kept cCons [] 0 then false
                  else if !I.kept cCons [] 1 then false
                  else if I.alias cMk != cMk then false
                  else if I.alias cNil != cNil then false
                  else if I.alias cCons != cCons then false
                  else if cMk == cNil then false
                  else if cMk == cCons then false
                  else if cNil == cCons then false
                  else if !optNe I.known.natZero cMk then false
                  else if !optNe I.known.natSucc cMk then false
                  else if !optNe I.known.natZero cNil then false
                  else if !optNe I.known.natSucc cNil then false
                  else if !optNe I.known.natZero cCons then false
                  else if !optNe I.known.natSucc cCons then false
                  else if !optNe I.known.boolFalse cMk then false
                  else if !optNe I.known.boolTrue cMk then false
                  else if !optNe I.known.boolFalse cNil then false
                  else if !optNe I.known.boolTrue cNil then false
                  else if !optNe I.known.boolFalse cCons then false
                  else if !optNe I.known.boolTrue cCons then false
                  else if !optNe I.known.natZero bf then false
                  else if !optNe I.known.natSucc bf then false
                  else if !optNe I.known.natZero bt then false
                  else if !optNe I.known.natSucc bt then false
                  else if bf == bt then false
                  else match I.resolve.get? cMk with
                    | some (.array .mk _) => true
                    | _ => false

private def strArrClean (I : Erase.Input) : Bool :=
  if !I.hasArray then false
  else if !arrayPinsOkClean I then false
  else if !I.wordUnboxAtB .w8 then false
  else if !I.known.stringOfByteArray.any (I.unboxesAt0B · 2) then false
  else I.known.byteArrayMk.any (I.unboxesAt0B · 1)

private def registerArrayPins (I : Erase.Input) (s : St) : ERes Unit :=
  match registerBool I s with
  | .err e => .err e
  | .ok () s1 =>
      match registerOneCtor I I.known.listNil 0 s1 with
      | .err e => .err e
      | .ok () s2 => registerOneCtor I I.known.listCons 2 s2

private def ruleAlt (I : Erase.Input) (r : CId) (q : Profile) (base : Nat)
    (ind : CId) (j : Nat) (rule : Rule) (s : St) :
    ERes (IxCC.Key.CtorKey × Nat × List (Option Nat)) :=
  match I.decl? rule.ctor with
  | some (.ctor _ _ ind' cidx _ nf _) =>
      if !(ind' == ind && cidx == j && nf == rule.fields) then
        errAt "erase-recursor" s!"rule {j} of {r} is not constructor {j} of its inductive" (some r)
      else
        let qc := I.ctorProfile r q
        let arity := I.keptCount rule.ctor qc nf
        match registerCtor (I.alias rule.ctor) cidx arity s with
        | .err e => .err e
        | .ok () s1 =>
            let fields := (List.range nf).map fun i =>
              if I.kept rule.ctor qc i then some (base + I.rank rule.ctor qc i) else none
            .ok (I.ctorKey rule.ctor, arity, fields) s1
  | _ => errAt "erase-recursor" s!"rule {j} of {r} does not name a constructor" (some r)

mutual

private def registerForm (I : Erase.Input) (v : IxCC.Src.Value) (s : St) : ERes Unit :=
  match v with
  | .con c ls _ fs =>
      match I.decl? c with
      | some (.ctor _ _ ind cidx _ nf _) =>
          let q := Profile.normalize (IxCC.Src.profileOf ls) (I.lvls c)
          match registerFormFields I c q 0 fs s with
          | .err e => .err e
          | .ok () s1 =>
              if I.hasArray && some c == I.known.arrayMk then
                if !arrayPinsOkClean I then
                  errAt "erase-array" s!"{ArrayOp.mk.leanName}: array/list/bool pins are incomplete"
                else registerArrayPins I s1
              else
                match I.unbox? ind q with
                | some _ =>
                    if I.keptCount c q nf == 1 then .ok () s1
                    else errAt "erase-S2" s!"unboxed {ind} with {I.keptCount c q nf} kept fields" (some c)
                | none => registerCtor (I.alias c) cidx (I.keptCount c q nf) s1
      | _ => errAt "erase-const-kind" "not a constructor" (some c)
  | _ => .ok () s

private def registerFormFields (I : Erase.Input) (c : CId) (q : Profile) :
    Nat → List IxCC.Src.Value → St → ERes Unit
  | _, [], s => .ok () s
  | j, f :: fs, s =>
      if I.kept c q j then
        match registerForm I f s with
        | .err e => .err e
        | .ok () s1 => registerFormFields I c q (j + 1) fs s1
      else if f.isIrr then
        registerFormFields I c q (j + 1) fs s
      else
        errAt "erase-S2" s!"field {j} of {c} is dropped but built from a relevant argument" (some c)

end

mutual

private def formOkBClean (I : Erase.Input) : IxCC.Src.Value → Bool
  | .lit _ | .irr .. => true
  | .con c _ ps fs =>
    match I.decl? c with
    | some (.ctor _ _ ind _ _ nf _) =>
      fs.length == nf &&
        match I.unbox? ind [] with
        | some j => I.kept c [] j && formOkNthBClean I j fs && irrExceptB j 0 fs
        | none =>
          if I.hasArray && I.known.arrayMk == some c then
            arrayPinsOkClean I && ps.length == 1 && I.kept c [] 0 && formOkNthBClean I 0 fs
          else formOkKeptBClean I c 0 fs
    | _ => false
  | .str _ | .clo .. | .pap .. => false

private def formOkKeptBClean (I : Erase.Input) (c : CId) : Nat → List IxCC.Src.Value → Bool
  | _, [] => true
  | i, f :: fs =>
    (if I.kept c [] i then formOkBClean I f else f.isIrr) && formOkKeptBClean I c (i + 1) fs

private def formOkNthBClean (I : Erase.Input) : Nat → List IxCC.Src.Value → Bool
  | _, [] => false
  | 0, f :: _ => formOkBClean I f
  | j + 1, _ :: fs => formOkNthBClean I j fs

end

private def strForm (I : Erase.Input) (str : String) (s : St) : ERes IxCC.Lam.Term :=
  match I.pinProg.strExpand? str with
  | none => .ok (.lit (.str str)) s
  | some v =>
      if strArrClean I then
        match registerArrayPins I s with
        | .err e => .err e
        | .ok () s1 => .ok (strTerm I str) s1
      else
        match registerForm I v s with
        | .err e => .err e
        | .ok () s1 =>
            if !formOkBClean I v then
              errAt "erase-const-kind" "a string literal's constructor form is not a constructor value"
            else
              match eraseValWith I (fun _ => none) v with
              | some w => .ok (valTerm I w) s1
              | none => errAt "erase-const-kind" "a string literal's constructor form has no erasure"

/-! ## Fuel-Indexed First-Order Term Eraser (Single `Nat.rec`, Zero `eval`/`minor` Closures, Zero `brecOn`) -/

private inductive ConstClass where
  | special (h : IxCC.Src.Head)
  | plain
  | err (code msg : String)

private def classifyConst (I : Erase.Input) (c : CId) : ConstClass :=
  match I.resolve.get? c with
  | some (.prim op) => .special (.prim op)
  | some (.word w op _) => .special (.word w op)
  | some (.array op _) => .special (.array op)
  | some (.limb op _) => .err "erase-const-kind" s!"limb entry {op.leanName} outside Phase 1"
  | some (.case _) => .special (.cases c)
  | some (.csimp ..) | some (.eqn ..) => .plain
  | none =>
      match I.decl? c with
      | some (.ctor ..) => .special (.ctor c)
      | some (.recr ..) => .special (.recr c)
      | some (.quot .ctor ..) => .special (.quotMk c)
      | some (.quot .lift ..) => .special (.quotLift c)
      | some (.defn .defn .safe ..) => .plain
      | some (.defn .opaq .safe ..) =>
          if I.isOpaqueByValue c then .plain
          else .err "erase-const-kind" "an opaque outside the allowlist"
      | some d => .err "erase-const-kind" s!"a {d.kindName} in a relevant position"
      | none => .err "erase-const-kind" "a reference without a declaration"

private inductive ETarget where
  | term (t : IxCC.Src.Term)
  | special (h : IxCC.Src.Head) (q : Profile) (args : List IxCC.Src.Term.Arg)
  | sat (h : IxCC.Src.Head) (q : Profile) (args : List IxCC.Src.Term.Arg)
  | plainConst (f : CId) (q : Profile) (args : List IxCC.Src.Term.Arg)
  | refTerm (ref : Ref)
  | minorApp (minor : Ref) (fields : List (Option Nat))

private def eraseLoop (I : Erase.Input) : Nat → Cx → ETarget → St → ERes IxCC.Lam.Term
  | 0, _, _, _ => errAt "erase-fuel" "term nesting exceeds the erasure fuel"
  | fuel + 1, cx, target, s =>
    let eval (c : Cx) (tm : IxCC.Src.Term) (st : St) : ERes IxCC.Lam.Term :=
      eraseLoop I fuel c (.term tm) st
    let evalRef (c : Cx) (ref : Ref) (st : St) : ERes IxCC.Lam.Term :=
      eraseLoop I fuel c (.refTerm ref) st
    let evalMinor (c : Cx) (minor : Ref) (fields : List (Option Nat)) (st : St) : ERes IxCC.Lam.Term :=
      eraseLoop I fuel c (.minorApp minor fields) st
    let rec strictArgs (cx' : Cx) : List IxCC.Src.Term.Arg → St → ERes (List (IxCC.Lam.Term × IxCC.Lam.Mode))
      | [], st => .ok [] st
      | (a, m, r) :: as, st =>
          let step : ERes (IxCC.Lam.Term × IxCC.Lam.Mode) :=
            if r.irrP cx'.prof then .ok (.box, .strict) st
            else match m with
              | .strict =>
                  match eval cx' a st with
                  | .err e => .err e
                  | .ok t st1 => .ok (t, .strict) st1
              | .byName => errAt "erase-mode" "a by-name argument outside Lazify's positions"
          match step with
          | .err e => .err e
          | .ok p st1 =>
              match strictArgs cx' as st1 with
              | .err e => .err e
              | .ok ps st2 => .ok (p :: ps) st2
    let rec bindArgs : Cx → List (IxCC.Src.Term.Arg × Bool) → St →
        ERes (List IxCC.Lam.Term × List Ref × Cx)
      | cx', [], st => .ok ([], [], cx') st
      | cx', ((a, m, r), nameOk) :: rest, st =>
          if r.irrP cx'.prof then
            match bindArgs cx' rest st with
            | .err e => .err e
            | .ok (ls, rs, cx'') st1 => .ok (ls, .box :: rs, cx'') st1
          else match m with
            | .byName =>
                if !nameOk then errAt "erase-mode" "a by-name argument outside Lazify's positions"
                else match bindArgs cx' rest st with
                  | .err e => .err e
                  | .ok (ls, rs, cx'') st1 => .ok (ls, .name a :: rs, cx'') st1
            | .strict =>
                match eval cx' a st with
                | .err e => .err e
                | .ok v st1 =>
                    match bindArgs (cx'.extra 1) rest st1 with
                    | .err e => .err e
                    | .ok (ls, rs, cx'') st2 => .ok (v :: ls, .lvl cx'.depth :: rs, cx'') st2
    let rec ctorFields (cx' : Cx) (c : CId) (q : Profile) :
        List IxCC.Src.Term.Arg → Nat → St → ERes (List IxCC.Lam.Term)
      | [], _, st => .ok [] st
      | (a, m, r) :: rest, j, st =>
          if I.kept c q j then
            let step : ERes IxCC.Lam.Term :=
              if r.irrP cx'.prof then .ok .box st
              else match m with
                | .strict => eval cx' a st
                | .byName => errAt "erase-mode" "a by-name argument outside Lazify's positions"
            match step with
            | .err e => .err e
            | .ok tm st1 =>
                match ctorFields cx' c q rest (j + 1) st1 with
                | .err e => .err e
                | .ok tms st2 => .ok (tm :: tms) st2
          else if !r.irrP cx'.prof then
            errAt "erase-S2" s!"field {j} of {c} is dropped but built from a relevant argument" (some c)
          else
            ctorFields cx' c q rest (j + 1) st
    let rec casesAlts (cx' : Cx) (r : CId) (q : Profile) (ind : CId) (refs : List Ref) (minorBase : Nat) :
        List Rule → Nat → St → ERes (List IxCC.Lam.Alt)
      | [], _, st => .ok [] st
      | rule :: rest, j, st =>
          match ruleAlt I r q cx'.depth ind j rule st with
          | .err e => .err e
          | .ok (k, arity, fields) st1 =>
              match evalMinor (cx'.extra arity) (refs.getD (minorBase + j) .box) fields st1 with
              | .err e => .err e
              | .ok body st2 =>
                  match casesAlts cx' r q ind refs minorBase rest (j + 1) st2 with
                  | .err e => .err e
                  | .ok alts st3 => .ok (IxCC.Lam.Alt.mk k arity body :: alts) st3
    let rec recArgTerms (cx' : Cx) (r : CId) (q : Profile) (np nmot nmin : Nat) :
        List Ref → Nat → St → ERes (List (IxCC.Lam.Term × IxCC.Lam.Mode))
      | [], _, st => .ok [] st
      | ref :: rest, i, st =>
          let isMinor := np + nmot ≤ i && i < np + nmot + nmin
          let stepRes : ERes (IxCC.Lam.Term × IxCC.Lam.Mode) :=
            if !isMinor then
              match evalRef cx' ref st with
              | .err e => .err e
              | .ok tm st1 => .ok (tm, .strict) st1
            else
              let j := i - (np + nmot)
              let binderName := !I.paramIrr r q i
              let sig := minorSig I r q j
              match ref with
              | .box =>
                  if binderName then errAt "erase-C2" s!"an irrelevant minor {j} for a relevant binder" (some r)
                  else .ok (.box, .strict) st
              | .lvl l =>
                  if !binderName then errAt "erase-C2" s!"a relevant minor {j} for an irrelevant binder" (some r)
                  else if hasName sig then errAt "erase-minor" s!"a strict minor {j} dispatched by name (S25)" (some r)
                  else .ok (cx'.lvl l, .name) st
              | .name m =>
                  if !binderName then errAt "erase-C2" s!"a relevant minor {j} for an irrelevant binder" (some r)
                  else if !hasName sig then
                    match eval cx' m st with
                    | .err e => .err e
                    | .ok tm st1 => .ok (tm, .name) st1
                  else match m with
                    | .var v =>
                        match cx'.ctx[v]? with
                        | some (some l) =>
                            if cx'.minors.lookup l == some sig then .ok (cx'.lvl l, .name) st
                            else errAt "erase-minor" s!"minor {j} forwards a binder with another dispatch (S25)" (some r)
                        | _ => errAt "erase-minor" s!"minor {j} is a variable, not a λ-telescope (S25)" (some r)
                    | _ =>
                        if m.lamCount < sig.length then
                          errAt "erase-minor" s!"minor {j} is not a λ-telescope of {sig.length} binders (S25)" (some r)
                        else match eval cx' m st with
                          | .err e => .err e
                          | .ok tm st1 =>
                              match IxCC.Lam.Term.setModes sig tm with
                              | some tm' => .ok (tm', .name) st1
                              | none => errAt "erase-minor" s!"minor {j} lost its λs (S25)" (some r)
          match stepRes with
          | .err e => .err e
          | .ok p st1 =>
              match recArgTerms cx' r q np nmot nmin rest (i + 1) st1 with
              | .err e => .err e
              | .ok ps st2 => .ok (p :: ps) st2
    let rec lazyArgList (cx' : Cx) (f : CId) (modes : List IxCC.Lam.Mode) :
        List IxCC.Src.Term.Arg → Nat → St → ERes (List (IxCC.Lam.Term × IxCC.Lam.Mode))
      | [], _, st => .ok [] st
      | (x, m, r) :: rest, i, st =>
          let stepRes : ERes (IxCC.Lam.Term × IxCC.Lam.Mode) :=
            match modes.getD i .strict, r.irrP cx'.prof, m with
            | .strict, true, _ => .ok (.box, .strict) st
            | .name, false, .byName =>
                match eval cx' x st with
                | .err e => .err e
                | .ok tm st1 => .ok (tm, .name) st1
            | .name, false, .strict =>
                errAt "erase-mode" s!"lazy argument {i} of {f} is not by name" (some f)
            | _, _, _ =>
                errAt "erase-C2" s!"lazy argument {i} of {f} disagrees with its parameter" (some f)
          match stepRes with
          | .err e => .err e
          | .ok p st1 =>
              match lazyArgList cx' f modes rest (i + 1) st1 with
              | .err e => .err e
              | .ok ps st2 => .ok (p :: ps) st2
    match target with
    | .refTerm ref =>
      match ref with
      | .box => .ok .box s
      | .lvl l => .ok (cx.lvl l) s
      | .name tm => eval cx tm s
    | .minorApp minor fields =>
      let fieldArgs := fields.map fun
        | some l => (cx.lvl l, IxCC.Lam.Mode.strict)
        | none => (IxCC.Lam.Term.box, IxCC.Lam.Mode.strict)
      match minor with
      | .box => .ok (IxCC.Lam.Term.apps .box fieldArgs) s
      | .lvl l => .ok (IxCC.Lam.Term.apps (cx.lvl l) fieldArgs) s
      | .name m =>
          let (p, body) := peelUpTo fields.length m
          match eval (cx.under (fields.take p)) body s with
          | .err e => .err e
          | .ok body' st1 => .ok (IxCC.Lam.Term.apps (.tick body') (fieldArgs.drop p)) st1
    | .special h q args =>
      let a := headArity I h
      if args.length < a then
        let (g, st1) := globalId (.wrapper h q) s
        match strictArgs cx args st1 with
        | .err e => .err e
        | .ok ps st2 => .ok (IxCC.Lam.Term.apps (.glob g) ps) st2
      else
        match eraseLoop I fuel cx (.sat h q (args.take a)) s with
        | .err e => .err e
        | .ok tm st1 =>
            match strictArgs cx (args.drop a) st1 with
            | .err e => .err e
            | .ok ps st2 => .ok (IxCC.Lam.Term.apps tm ps) st2
    | .plainConst f q args =>
      let variant := match I.lazy.get? f with
        | some a => if args.length ≥ a && hasName (lazyModes I f q a) then some a else none
        | none => none
      match variant with
      | some a =>
          let modes := lazyModes I f q a
          match lazyArgList cx f modes (args.take a) 0 s with
          | .err e => .err e
          | .ok lazyArgs st1 =>
              let (g, st2) := globalId (.byName f q) st1
              match strictArgs cx (args.drop a) st2 with
              | .err e => .err e
              | .ok restArgs st3 => .ok (IxCC.Lam.Term.apps (.glob g) (lazyArgs ++ restArgs)) st3
      | none =>
          let (g, st1) := globalId (.const f q) s
          match strictArgs cx args st1 with
          | .err e => .err e
          | .ok ps st2 => .ok (IxCC.Lam.Term.apps (.glob g) ps) st2
    | .sat h q args =>
      match h with
      | .prim op =>
          let r0 := if op.isPredicate then registerBool I s else .ok () s
          match r0 with
          | .err e => .err e
          | .ok () st1 =>
              match strictArgs cx args st1 with
              | .err e => .err e
              | .ok ps st2 => .ok (.prim (Prim.ofSrc op) (ps.map (·.1))) st2
      | .word w op =>
          if !(I.wordUnboxAtB w && I.wordUnboxAtB (op.resultWidth w)) then
            errAt "erase-word" s!"{op.leanName w}: word constructors do not unbox"
          else match strictArgs cx args s with
            | .err e => .err e
            | .ok ps st1 => .ok (.prim (.word w op) (ps.map (·.1))) st1
      | .array op =>
          if !(I.hasArray && arrayPinsOkClean I) then
            errAt "erase-array" s!"{op.leanName}: array/list/bool pins are incomplete"
          else match I.known.boolFalse, I.known.boolTrue with
            | some bf, some bt =>
                if op.isNatRep && !I.wordUnboxAtB .w64 then
                  errAt "erase-array" s!"{op.leanName}: UInt64 constructors do not unbox"
                else match registerArrayPins I s with
                  | .err e => .err e
                  | .ok () st1 =>
                      match bindArgs cx (args.map (·, false)) st1 with
                      | .err e => .err e
                      | .ok (lets, refs, cx'') st2 =>
                          match evalRef cx'' (refs.getD op.firstArg .box) st2 with
                          | .err e => .err e
                          | .ok v1 st3 =>
                              match evalRef cx'' (refs.getD 2 .box) st3 with
                              | .err e => .err e
                              | .ok v2 st4 =>
                                  match evalRef cx'' (refs.getD 3 .box) st4 with
                                  | .err e => .err e
                                  | .ok v3 st5 =>
                                      match arrayPrimTerm bt bf op v1 v2 v3 with
                                      | some body => .ok (wrapLets lets body) st5
                                      | none => errAt "erase-array" s!"array head {op.leanName} unsupported"
            | _, _ => errAt "erase-array" "missing Bool pins"
      | .limb op => errAt "erase-const-kind" s!"limb head {op.leanName} outside Phase 1"
      | .ctor c =>
          match I.decl? c with
          | some (.ctor _ _ ind cidx np nf _) =>
              if some c == I.known.natZero then .ok (.lit (.nat 0)) s
              else match bindArgs cx ((args.take np).map (·, false)) s with
                | .err e => .err e
                | .ok (lets, _, cx'') st1 =>
                    let fieldArgs := args.drop np
                    if some c == I.known.natSucc then
                      match strictArgs cx'' fieldArgs st1 with
                      | .err e => .err e
                      | .ok fs st2 =>
                          .ok (wrapLets lets (.prim .natAdd (fs.map (·.1) ++ [.lit (.nat 1)]))) st2
                    else match ctorFields cx'' c q fieldArgs 0 st1 with
                      | .err e => .err e
                      | .ok fields st2 =>
                          if I.hasArray && some c == I.known.arrayMk then
                            errAt "erase-array" "Array.mk must be resolved through .array .mk" (some c)
                          else match I.unbox? ind q with
                            | some _ =>
                                match fields with
                                | [f] => .ok (wrapLets lets f) st2
                                | _ => errAt "erase-S2" s!"unboxed {ind} with {fields.length} kept fields" (some c)
                            | none =>
                                match registerCtor (I.alias c) cidx (I.keptCount c q nf) st2 with
                                | .err e => .err e
                                | .ok () st3 => .ok (wrapLets lets (.con (I.ctorKey c) fields)) st3
          | _ => errAt "erase-const-kind" "not a constructor" (some c)
      | .quotMk _ =>
          match bindArgs cx (args.map (·, false)) s with
          | .err e => .err e
          | .ok (lets, refs, cx'') st1 =>
              match evalRef cx'' (refs.getD 2 .box) st1 with
              | .err e => .err e
              | .ok tm st2 => .ok (wrapLets lets tm) st2
      | .quotLift _ =>
          match bindArgs cx (args.map (·, false)) s with
          | .err e => .err e
          | .ok (lets, refs, cx'') st1 =>
              match evalRef cx'' (refs.getD 3 .box) st1 with
              | .err e => .err e
              | .ok f st2 =>
                  match evalRef cx'' (refs.getD 5 .box) st2 with
                  | .err e => .err e
                  | .ok qv st3 => .ok (wrapLets lets (.tick (.app f qv .strict))) st3
      | .cases c =>
          match I.resolve.get? c with
          | some (.case r) =>
              match I.decl? r with
              | some (.recr _ _ _ np _ _ ni ind rules _) =>
                  let minorBase := np + 1 + ni + 1
                  let taggedArgs := args.zipIdx.map fun (a, i) => (a, decide (minorBase ≤ i))
                  match bindArgs cx taggedArgs s with
                  | .err e => .err e
                  | .ok (lets, refs, cx'') st1 =>
                      match I.kindAt r q with
                      | some .empty => .ok (wrapLets lets (.tick .trap)) st1
                      | some (.subsingleton _ srcs) =>
                          let fields := srcs.map fun
                            | .index i => (refs.getD (np + 1 + i) .box).level?
                            | .proof => none
                          match evalMinor cx'' (refs.getD minorBase .box) fields st1 with
                          | .err e => .err e
                          | .ok tm st2 => .ok (wrapLets lets (.tick tm)) st2
                      | some .ordinary =>
                          let major := refs.getD (np + 1 + ni) .box
                          match major with
                          | .box => errAt "erase-C4" "an ordinary eliminator with an irrelevant major" (some r)
                          | _ =>
                              match I.unbox? ind q with
                              | some j =>
                                  let fields := (List.range (unboxFields I ind)).map fun i =>
                                    if i == j then major.level? else none
                                  match evalMinor cx'' (refs.getD minorBase .box) fields st1 with
                                  | .err e => .err e
                                  | .ok tm st2 => .ok (wrapLets lets (.tick tm)) st2
                              | none =>
                                  if I.hasArray && I.isArrayInd ind then
                                    if !arrayPinsOkClean I then
                                      errAt "erase-array" "Array eliminator: pins incomplete" (some r)
                                    else match registerArrayPins I st1 with
                                      | .err e => .err e
                                      | .ok () st2 =>
                                          match evalRef cx'' major st2 with
                                          | .err e => .err e
                                          | .ok scrut st3 =>
                                              match evalMinor (cx''.extra 1) (refs.getD minorBase .box) [some cx''.depth] st3 with
                                              | .err e => .err e
                                              | .ok b st4 =>
                                                  .ok (wrapLets lets (.tick (.letE letC (.prim (.arr .toList) [scrut]) b))) st4
                                  else match evalRef cx'' major st1 with
                                    | .err e => .err e
                                    | .ok scrut st2 =>
                                        match casesAlts cx'' r q ind refs minorBase rules 0 st2 with
                                        | .err e => .err e
                                        | .ok alts st3 => .ok (wrapLets lets (.tick (.case scrut alts none))) st3
                      | none => errAt "erase-recursor" "a recursor without a derived kind" (some r)
              | _ => errAt "erase-recursor" "a case key without a recursor" (some c)
          | _ => errAt "erase-recursor" "a case key without a case entry" (some c)
      | .recr r =>
          match I.decl? r with
          | some (.recr _ _ _ np nmot nmin ni _ _ _) =>
              let taggedArgs := args.zipIdx.map fun (a, i) =>
                (a, decide (np + nmot ≤ i ∧ i < np + nmot + nmin))
              match bindArgs cx taggedArgs s with
              | .err e => .err e
              | .ok (lets, refs, cx'') st1 =>
                  let badMajor :=
                    match I.kindAt r q, refs.getD (np + nmot + nmin + ni) .box with
                    | some .ordinary, .box => true
                    | _, _ => false
                  if badMajor then
                    errAt "erase-C4" "an ordinary eliminator with an irrelevant major" (some r)
                  else match recArgTerms cx'' r q np nmot nmin refs 0 st1 with
                    | .err e => .err e
                    | .ok argTerms st2 =>
                        let (g, st3) := globalId (.recStar r q) st2
                        .ok (wrapLets lets (IxCC.Lam.Term.apps (.glob g) argTerms)) st3
          | _ => errAt "erase-recursor" "not a recursor" (some r)
    | .term t =>
      match t with
      | .var i =>
          match cx.ctx[i]? with
          | some (some l) => .ok (cx.lvl l) s
          | some none => .ok .box s
          | none => errAt "erase-scope" s!"variable #{i} out of scope"
      | .sort _ | .pi .. => .ok .box s
      | .natLit n => .ok (.lit (.nat n)) s
      | .strLit str => strForm I str s
      | .lam b _ body =>
          match eval cx.bind body s with
          | .err e => .err e
          | .ok body' s1 => .ok (.lam .strict b.mode.input body') s1
      | .letE _ m r _ v b =>
          let vRes := if r.irrP cx.prof then .ok .box s else eval cx v s
          match vRes with
          | .err e => .err e
          | .ok v' s1 =>
              match eval cx.bind b s1 with
              | .err e => .err e
              | .ok b' s2 => .ok (.letE m v' b') s2
      | .proj si i e =>
          match eval cx e s with
          | .err err => .err err
          | .ok e' s1 =>
              match I.ctorsOf si with
              | [k] =>
                  match I.fields? k with
                  | none => errAt "erase-record" "a structure without field classes" (some k)
                  | some fields =>
                      match fields[i]? with
                      | none => errAt "erase-proj" s!"projection of field {i} beyond fields" (some si)
                      | some cls =>
                          if cls.dropP [] then .ok (.letE letC e' .box) s1
                          else if I.hasArray && some k == I.known.arrayMk && i == 0 then
                            if !arrayPinsOkClean I then
                              errAt "erase-array" "Array.toList projection: pins incomplete" (some k)
                            else match registerArrayPins I s1 with
                              | .err err => .err err
                              | .ok () s2 => .ok (.prim (.arr .toList) [e']) s2
                          else if (I.unbox? si []).isSome then .ok e' s1
                          else match I.decl? k with
                            | some (.ctor _ _ _ cidx _ nf _) =>
                                match registerCtor (I.alias k) cidx (I.keptCount k [] nf) s1 with
                                | .err err => .err err
                                | .ok () s2 => .ok (.proj (I.ctorKey k) (I.rank k [] i) e') s2
                            | _ => errAt "erase-proj" "not a constructor" (some k)
              | _ => errAt "erase-proj" s!"projection out of {si}, not a structure" (some si)
      | .const .. | .app .. =>
          let (head, args) := t.spineL
          match head with
          | .const c us =>
              if us.length > I.lvls c then
                errAt "erase-univs" s!"{us.length} universe arguments for {I.lvls c} parameters" (some c)
              else
                let q := I.profileOf c cx.prof us
                match classifyConst I c with
                | .special h => eraseLoop I fuel cx (.special h q args) s
                | .plain => eraseLoop I fuel cx (.plainConst c q args) s
                | .err code msg => errAt code msg (some c)
          | _ =>
              match eval cx head s with
              | .err e => .err e
              | .ok h s1 =>
                  match strictArgs cx args s1 with
                  | .err e => .err e
                  | .ok ps s2 => .ok (IxCC.Lam.Term.apps h ps) s2

private def termFuel : Nat := IxCC.Src.maxTermDepth * 4 + 1024
private def loopFuel : Nat := 1 <<< 24

private def eraseTerm (I : Erase.Input) (cx : Cx) (t : IxCC.Src.Term) (s : St) :
    ERes IxCC.Lam.Term :=
  eraseLoop I termFuel cx (.term t) s

private def constBody (I : Erase.Input) (c : CId) (q : Profile) (s : St) : ERes IxCC.Lam.Term :=
  let cx : Cx := { prof := q, ctx := [], depth := 0 }
  match I.resolve.get? c with
  | some (.csimp g vs _) => eraseTerm I cx (.const g vs) s
  | some (.eqn _ body) => eraseTerm I cx body s
  | some _ => errAt "erase-const-kind" "a special head has no δ body" (some c)
  | none =>
      match I.decl? c with
      | some (.defn .defn .safe _ _ v) => eraseTerm I cx v s
      | some (.defn .opaq .safe _ _ v) =>
          if I.isOpaqueByValue c then eraseTerm I cx v s
          else errAt "erase-const-kind" "an opaque outside the allowlist" (some c)
      | some d => errAt "erase-const-kind" s!"a {d.kindName} has no δ body" (some c)
      | none => errAt "erase-const-kind" "no declaration" (some c)

private def ruleArgsLoop (I : Erase.Input) (q : Profile) (cx : Cx) :
    List IxCC.Src.Term.Arg → St → ERes (List (IxCC.Lam.Term × IxCC.Lam.Mode))
  | [], s => .ok [] s
  | (a, m, rl) :: rest, s =>
      let stepRes : ERes (IxCC.Lam.Term × IxCC.Lam.Mode) :=
        if rl.irrP q then .ok (.box, .strict) s
        else match eraseTerm I cx a s with
          | .err e => .err e
          | .ok t s1 =>
              if m == .byName then .ok (t, .name) s1 else .ok (t, .strict) s1
      match stepRes with
      | .err e => .err e
      | .ok p s1 =>
          match ruleArgsLoop I q cx rest s1 with
          | .err e => .err e
          | .ok ps s2 => .ok (p :: ps) s2

private def ruleBody (I : Erase.Input) (r : CId) (q : Profile) (pre depth : Nat)
    (minors : List (Nat × List IxCC.Lam.Mode)) (rule : Rule)
    (fields : List (Option Nat)) (s : St) : ERes IxCC.Lam.Term :=
  let total := pre + rule.fields
  let (n, body) := peelUpTo total rule.rhs
  if !(n == total && fields.length == rule.fields) then
    errAt "erase-recursor" s!"a rule of {r} is not a λ over its parameters and fields" (some r)
  else
    let cx0 : Cx := { prof := q, ctx := [], depth, minors }
    let cx := cx0.under ((List.range pre).map some ++ fields)
    let (head, args) := body.spineL
    match head with
    | .var v =>
        match eraseTerm I cx head s with
        | .err e => .err e
        | .ok h s1 =>
            match ruleArgsLoop I q cx args s1 with
            | .err e => .err e
            | .ok args' s2 =>
                let modes := args'.map (·.2)
                if hasName modes then
                  match cx.ctx[v]? with
                  | some (some l) =>
                      if cx.minors.lookup l == some modes then
                        .ok (IxCC.Lam.Term.apps h args') s2
                      else
                        errAt "erase-minor" s!"a rule of {r} applies a binder by name outside its dispatch" (some r)
                  | _ => errAt "erase-minor" s!"a rule of {r} applies a non-minor by name" (some r)
                else
                  .ok (IxCC.Lam.Term.apps h args') s2
    | _ => eraseTerm I cx body s

private def recStarAlts (I : Erase.Input) (r : CId) (q : Profile)
    (pre arity : Nat) (minors : List (Nat × List IxCC.Lam.Mode)) (ind : CId) :
    List Rule → Nat → St → ERes (List IxCC.Lam.Alt)
  | [], _, s => .ok [] s
  | rule :: rest, j, s =>
      match ruleAlt I r q arity ind j rule s with
      | .err e => .err e
      | .ok (k, n, fields) s1 =>
          match ruleBody I r q pre (arity + n) minors rule fields s1 with
          | .err e => .err e
          | .ok rb s2 =>
              match recStarAlts I r q pre arity minors ind rest (j + 1) s2 with
              | .err e => .err e
              | .ok alts s3 => .ok (IxCC.Lam.Alt.mk k n rb :: alts) s3

private def recStarBody (I : Erase.Input) (r : CId) (q : Profile) (s : St) : ERes IxCC.Lam.Term :=
  match I.decl? r with
  | some (.recr _ _ _ np nmot nmin ni ind rules _) =>
      let pre := np + nmot + nmin
      let arity := pre + ni + 1
      let modes := (List.range arity).map fun i =>
        if np + nmot ≤ i && i < pre && !I.paramIrr r q i then IxCC.Lam.Mode.name else .strict
      let minors := ((List.range nmin).filter fun j => modes.getD (np + nmot + j) .strict == .name).map
        fun j => (np + nmot + j, minorSig I r q j)
      let bodyRes : ERes IxCC.Lam.Term :=
        match I.kindAt r q with
        | some .empty => .ok .trap s
        | some (.subsingleton _ srcs) =>
            match (I.rulesOf r).head? with
            | none => errAt "erase-recursor" "a subsingleton recursor without a rule" (some r)
            | some rule =>
                let fields := srcs.map fun
                  | .index i => some (pre + i)
                  | .proof => none
                ruleBody I r q pre arity minors rule fields s
        | some .ordinary =>
            if (I.unbox? ind q).isSome then
              errAt "erase-unbox-elim" "an eliminator of an unboxed structure" (some r)
            else if I.hasArray && I.isArrayInd ind then
              if !arrayPinsOkClean I then
                errAt "erase-array" "Array recursor: array/list/bool pins are incomplete" (some r)
              else match I.known.arrayMk with
                | none => errAt "erase-array" "missing Array.mk pin" (some r)
                | some cMk =>
                    match registerArrayPins I s with
                    | .err e => .err e
                    | .ok () s1 =>
                        match rules.head? with
                        | none => errAt "erase-recursor" "Array recursor without a rule" (some r)
                        | some rule =>
                            if !(rule.ctor == cMk && rule.fields == 1) then
                              errAt "erase-recursor" "Array recursor rule does not match Array.mk" (some r)
                            else match ruleBody I r q pre (arity + 1) minors rule [some arity] s1 with
                              | .err e => .err e
                              | .ok rbody s2 => .ok (.letE letC (.prim (.arr .toList) [.var 0]) rbody) s2
            else
              match recStarAlts I r q pre arity minors ind rules 0 s with
              | .err e => .err e
              | .ok alts s1 => .ok (.case (.var 0) alts none) s1
        | none => errAt "erase-recursor" "a recursor without a derived kind" (some r)
      match bodyRes with
      | .err e => .err e
      | .ok body s1 => .ok (IxCC.Lam.Term.lams modes body) s1
  | _ => errAt "erase-recursor" "not a recursor" (some r)

private def wrapperBody (I : Erase.Input) (h : IxCC.Src.Head) (q : Profile) (s : St) :
    ERes IxCC.Lam.Term :=
  let a := headArity I h
  let modes := List.replicate a IxCC.Lam.Mode.strict
  let cx : Cx := { prof := q, ctx := (List.range a).reverse.map some, depth := a }
  match h with
  | .prim op =>
      .ok (IxCC.Lam.Term.lams modes (.prim (Prim.ofSrc op) ((List.range a).map fun i => cx.lvl i))) s
  | .word w op =>
      if !(I.wordUnboxAtB w && I.wordUnboxAtB (op.resultWidth w)) then
        errAt "erase-word" s!"{op.leanName w}: the word constructors do not unbox to their number"
      else
        .ok (IxCC.Lam.Term.lams modes (.prim (.word w op) ((List.range a).map fun i => cx.lvl i))) s
  | .array op =>
      if !(I.hasArray && arrayPinsOkClean I) then
        errAt "erase-array" s!"{op.leanName}: array/list/bool pins are incomplete"
      else match I.known.boolFalse, I.known.boolTrue with
        | some bf, some bt =>
            if op.isNatRep && !I.wordUnboxAtB .w64 then
              errAt "erase-array" s!"{op.leanName}: UInt64 constructors do not unbox"
            else match registerArrayPins I s with
              | .err e => .err e
              | .ok () s1 =>
                  let v1 := if op.firstArg < a then cx.lvl op.firstArg else .box
                  let v2 := if 2 < a then cx.lvl 2 else .box
                  let v3 := if 3 < a then cx.lvl 3 else .box
                  match arrayPrimTerm bt bf op v1 v2 v3 with
                  | some body => .ok (IxCC.Lam.Term.lams modes body) s1
                  | none => errAt "erase-array" s!"array head {op.leanName} is not supported"
        | _, _ => errAt "erase-array" "missing Bool pins"
  | .limb op => errAt "erase-const-kind" s!"limb head {op.leanName} outside Phase 1"
  | .ctor c | .quotMk c | .quotLift c | .recr c | .cases c =>
      if I.headOf c != some h then
        errAt "erase-key" s!"a wrapper of a head that {c} is not" (some c)
      else
        let args := (List.range a).map fun i =>
          (IxCC.Src.Term.var (a - 1 - i), IxCC.Src.Mode.strict,
            if headReads I h i then Rel.rel else (I.params c).getD i .rel)
        match eraseLoop I termFuel cx (.sat h q args) s with
        | .err e => .err e
        | .ok body s1 => .ok (IxCC.Lam.Term.lams modes body) s1

private def keyBody (I : Erase.Input) (key : IxCC.Key.GKey) (s : St) :
    ERes (IxCC.Lam.Term × IxCC.Ixon.V3.ResultMode) :=
  match key with
  | .const c q =>
      match constBody I c q s with
      | .err e => .err e
      | .ok body s1 => .ok (body, I.resultContract c) s1
  | .byName c q =>
      match I.lazy.get? c with
      | none => errAt "erase-lazy" "a by-name variant of a non-lazy constant" (some c)
      | some a =>
          if !((I.deltaBody c).map fun b => decide (a ≤ b.lamCount)).getD false then
            errAt "erase-lazy" s!"the δ body has fewer than {a} leading λs" (some c)
          else match constBody I c q s with
            | .err e => .err e
            | .ok body s1 =>
                match IxCC.Lam.Term.setModes (lazyModes I c q a) body with
                | some t => .ok (t, I.resultContract c) s1
                | none => errAt "erase-lazy" s!"the δ body has fewer than {a} leading λs" (some c)
  | .recStar r q =>
      match recStarBody I r q s with
      | .err e => .err e
      | .ok body s1 => .ok (body, .shared) s1
  | .wrapper h q =>
      match wrapperBody I h q s with
      | .err e => .err e
      | .ok body s1 => .ok (body, .shared) s1
  | _ => errAt "erase-key" "erasure does not make this key"

private def eraseQueue (I : Erase.Input) : Nat → St → ERes Unit
  | 0, _ => errAt "erase-budget" "more globals than the erasure budget"
  | fuel + 1, s =>
      match s.front with
      | (key, g) :: rest =>
          let s0 := { s with front := rest, current := some key }
          match keyBody I key s0 with
          | .err e => .err e
          | .ok (body, result) s1 =>
              let s2 := { s1 with
                globals := s1.globals.insert g { key, body, result }
                nodes := s1.nodes + body.nodes }
              eraseQueue I fuel s2
      | [] =>
          match s.back with
          | [] => .ok () s
          | back => eraseQueue I fuel { s with front := back.reverse, back := [] }

private def typeHeads : Nat → IxCC.Src.Term → List CId
  | 0, _ => []
  | fuel + 1, t =>
      match t.spine with
      | (.const c _, args) => c :: args.flatMap fun (a, _, _) => typeHeads fuel a
      | _ => []

private def fieldTypes (I : Erase.Input) (k : CId) : List IxCC.Src.Term :=
  match I.decl? k with
  | some (.ctor _ _ _ _ np _ ty) => (ty.pis.1.drop np).map (·.2)
  | _ => []

private def resultInds (I : Erase.Input) : Nat → List CId → List CId → List CId
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, t :: todo, seen =>
      if seen.contains t then resultInds I fuel todo seen
      else match I.decl? t with
        | some (.induct _ _ _ _ _ ctors) =>
            resultInds I fuel
              (todo ++ ctors.flatMap fun k => (fieldTypes I k).flatMap (typeHeads 128))
              (t :: seen)
        | _ => resultInds I fuel todo seen

private def resultCtors (I : Erase.Input) (c : CId) : List CId :=
  match I.decl? c with
  | none => []
  | some d =>
      let res := d.type.pis.2
      let pins := match res.spine.1 with
        | .const B _ =>
            if I.known.bool == some B then [I.known.boolFalse, I.known.boolTrue].filterMap id else []
        | _ => []
      pins ++ (resultInds I 1024 (typeHeads 128 res) []).flatMap fun t =>
        if I.known.nat == some t || (I.unbox? t []).isSome then [] else I.ctorsOf t

private def registerResultRows (I : Erase.Input) : List CId → St → ERes Unit
  | [], s => .ok () s
  | k :: ks, s =>
      match I.decl? k with
      | some (.ctor _ _ _ cidx _ nf _) =>
          if (s.ctors.get? (I.alias k)).isSome then registerResultRows I ks s
          else match registerCtor (I.alias k) cidx (I.keptCount k [] nf) s with
            | .err e => .err e
            | .ok () s1 => registerResultRows I ks s1
      | _ => registerResultRows I ks s

private def rootId (I : Erase.Input) (c : CId) (s : St) : ERes GlobalId :=
  let q := Profile.normalize [] (I.lvls c)
  match I.resolve.get? c, I.decl? c with
  | some (.csimp ..), _ | some (.eqn ..), _ | none, some (.defn .defn .safe ..) =>
      let (g, s1) := globalId (.const c q) s; .ok g s1
  | none, some (.defn .opaq .safe ..) =>
      if I.isOpaqueByValue c then
        let (g, s1) := globalId (.const c q) s; .ok g s1
      else errAt "erase-root" "an opaque root" (some c)
  | some (.prim op), _ => let (g, s1) := globalId (.wrapper (.prim op) q) s; .ok g s1
  | some (.word w op _), _ => let (g, s1) := globalId (.wrapper (.word w op) q) s; .ok g s1
  | some (.array op _), _ => let (g, s1) := globalId (.wrapper (.array op) q) s; .ok g s1
  | some (.case _), _ => let (g, s1) := globalId (.wrapper (.cases c) q) s; .ok g s1
  | none, some (.ctor ..) => let (g, s1) := globalId (.wrapper (.ctor c) q) s; .ok g s1
  | none, some (.recr ..) => let (g, s1) := globalId (.wrapper (.recr c) q) s; .ok g s1
  | none, some (.quot .ctor ..) => let (g, s1) := globalId (.wrapper (.quotMk c) q) s; .ok g s1
  | none, some (.quot .lift ..) => let (g, s1) := globalId (.wrapper (.quotLift c) q) s; .ok g s1
  | _, _ => errAt "erase-root" "a root without a δ body or a special head" (some c)

private def rootIds (I : Erase.Input) : List CId → St → ERes (List GlobalId)
  | [], s => .ok [] s
  | c :: cs, s =>
      match rootId I c s with
      | .err e => .err e
      | .ok g s1 =>
          match rootIds I cs s1 with
          | .err e => .err e
          | .ok gs s2 => .ok (g :: gs) s2

/-- Clean first-order `Src → Lam` erasure (`Src.Program → Checked → Except String Lam.Program`). -/
def eraseClean (p : IxCC.Src.Program) (ch : IxCC.Src.Relevance.Checked) :
    Except String IxCC.Lam.Program :=
  let I := Erase.Input.ofProgram p ch
  if !I.progWF then
    .error "erase: declarations are not structurally well formed (ProgWF)"
  else
    let badNatSucc := match I.known.natSucc with
      | some sn => !I.kept sn [] 0
      | none => false
    if badNatSucc then
      .error "erase (erase-pin): Nat.succ's field is not kept"
    else
      let s0Res : ERes Unit :=
        if I.hasArray then
          if !arrayPinsOkClean I then
            errAt "erase-array" "native array lowering requires pinned Array.mk, List, and Bool"
          else registerArrayPins I {}
        else .ok () {}
      match s0Res with
      | .err e => .error e
      | .ok () s0 =>
          match rootIds I I.roots s0 with
          | .err e => .error e
          | .ok roots s1 =>
              match eraseQueue I loopFuel s1 with
              | .err e => .error e
              | .ok () s2 =>
                  match registerResultRows I (I.roots.flatMap (resultCtors I)) s2 with
                  | .err e => .error e
                  | .ok () s3 =>
                      let ctors := s3.ctorOrder.reverse.filterMap s3.ctors.get?
                      .ok { globals := s3.globals, size := s3.next, roots, ctors,
                            known := I.lamKnown }

end IxCC.Bootstrap.SelfHost.EraseClean
