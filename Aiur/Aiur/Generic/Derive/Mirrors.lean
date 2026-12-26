import Aiur.Generic.Derive.Basic
import Aiur.Generic.LookupFacts
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Deriving mirrors

`mirrors` renders, for a closure of functions of the prepared program, a Lean
function per function (its *mirror*: the body run on values and a heap, with
fuel, `Option` for failure) and a lemma `of_eval` that every derivation of the
function is a run of its mirror. The lemma's script inverts the derivation
node by node (`Aiur.Generic.Refinement.Mirror`), applies the callees' lemmas at
calls (maps: `EvalFn.map_row`), and evaluates the mirror on what it found.
Functions the deriver cannot handle (recursive ones, hints, control,
generic calls, nested patterns) get a mirror without a lemma, or nothing. -/

namespace Aiur.Generic.Derive
open Aiur.Generic
open Aiur (Assertion BinOp Constant)

variable {F : Type} [Field F] [DecidableEq F] [Target F]

namespace Mirror

/-- What the renderer reads. -/
structure Ctx (F : Type) [DecidableEq F] where
  prog : Program F
  src : Aiur.Generic.Source F
  /-- Functions whose lemma is not generated (recursive ones or hints), assumed in callers. -/
  given : List String
  /-- The given functions a function reaches. -/
  needs : String → List String
  /-- Functions whose mirror definition has already been emitted. -/
  defined : List String := []
  /-- Precomputed set of function names (`O(1)` lookup). -/
  fnSet : Option (Std.HashSet String) := none
  /-- Precomputed set of defined mirror names (`O(1)` lookup). -/
  definedSet : Option (Std.HashSet String) := none
  /-- Precomputed index map for `given` (`O(1)` lookup). -/
  givenIdx : Option (Std.HashMap String Nat) := none
  /-- The function currently being rendered. -/
  self : String := ""
  /-- The single type parameter of the function currently being rendered, if generic. -/
  typeParam : Option String := none

/-- Whether `n` has a mirror already defined. -/
def Ctx.isDefined (ctx : Ctx F) (n : String) : Bool :=
  match ctx.definedSet with
  | some s => s.contains n
  | none => ctx.defined.contains n

/-- Index of `n` in `ctx.given`, if present. -/
def Ctx.givenIdxOf? (ctx : Ctx F) (n : String) : Option Nat :=
  match ctx.givenIdx with
  | some m => m.get? n
  | none => ctx.given.idxOf? n

/-- Index of `n` in `ctx.given` (or `ctx.given.length` if absent). -/
def Ctx.givenIdxOf (ctx : Ctx F) (n : String) : Nat :=
  (ctx.givenIdxOf? n).getD ctx.given.length

/-- Whether the function being rendered sequences with `bindPair` (`Target.mirrorPairBind`). -/
def Ctx.pairBind (ctx : Ctx F) : Bool := (Target.mirrorPairBind F).contains ctx.self

def Ctx.typesTerm (ctx : Ctx F) : String :=
  match ctx.typeParam with
  | none => "[]"
  | some tp => s!"[({q tp}, t_{tp})]"

abbrev M := StateT Nat (Except String)

def fresh (base : String) : M String := do
  let n ← get
  set (n + 1)
  return s!"{base}{n}"

def var (n : String) : String := "x_" ++ n

def ind (s : String) : String := "\n".intercalate ((s.splitOn "\n").map ("  " ++ ·))

def plainCallee : String → Option (List Ty) → Option String
  | n, none => some n
  | n, some [] => some n
  | _, _ => none

def isFunction (ctx : Ctx F) (n : String) : Bool :=
  match ctx.fnSet with
  | some s => s.contains n
  | none => ctx.prog.functions.any (·.name == n)

def constField (ctx : Ctx F) (n : String) (t : Ty) : M String :=
  match ctx.src.world.constant n (t.subst []) with
  | .ok (.literal c) => return field c
  | _ => throw s!"const {n} is not a literal"

/-- A flat pattern: binds and wildcards only. -/
def flatName : Pattern F → Option String
  | .bind n => some (var n)
  | .wildcard => some "_"
  | _ => none

def flatNames (ps : List (Pattern F)) : M (List String) :=
  ps.mapM fun p => match flatName p with
    | some n => pure n
    | none => throw "nested pattern"

/-- A constant pattern in `matchValue`: returns `(valueTerm, proofOfMatchesConst)`. -/
partial def constPat (ctx : Ctx F) : Pattern F → M (String × String)
  | .literal c =>
    return (s!".field {field c}", s!"MatchesConst.literal {field c}")
  | .global n (some t) => do
    let c ← constField ctx n t
    return (s!".field {c}",
      s!"MatchesConst.global (c := ({c} : F)) (eq_of_isLiteral (by decide +kernel))")
  | .tuple ps => do
    let items ← ps.mapM (constPat ctx)
    let vs := items.map (s!"({·.1})")
    let prf := items.foldr (fun (_, hp) acc => s!".cons ({hp}) ({acc})") ".nil"
    return (s!"Value.tuple {list vs}", s!"MatchesConst.tuple ({prf})")
  | .array ps => do
    let items ← ps.mapM (constPat ctx)
    let vs := items.map (s!"({·.1})")
    let prf := items.foldr (fun (_, hp) acc => s!".cons ({hp}) ({acc})") ".nil"
    return (s!"Value.tuple {list vs}", s!"MatchesConst.array ({prf})")
  | _ => throw "match arm pattern"

mutual
  /-- An atom: lines that bind it, the value term and the heap term. -/
  partial def atom (ctx : Ctx F) (e : Expr F) (h : String) : M (List String × String × String) := do
    match e with
    | .var n => return ([], var n, h)
    | .literal c => return ([], s!"(.field {field c})", h)
    | .global n (some t) => return ([], s!"(.field {← constField ctx n t})", h)
    | e =>
      let v ← fresh "v"
      let h' ← fresh "h"
      let code ← block ctx e h
      if ctx.pairBind then
        return ([s!"bindPair ({code}) fun {v} {h'} =>"], v, h')
      else
        return ([s!"let ({v}, {h'}) ← {code}"], v, h')

  partial def atoms (ctx : Ctx F) (es : List (Expr F)) (h : String) :
      M (List String × List String × String) := do
    let mut lines := []
    let mut vs := []
    let mut cur := h
    for e in es do
      let (ls, v, h') ← atom ctx e cur
      lines := lines ++ ls
      vs := vs ++ [v]
      cur := h'
    return (lines, vs, cur)

  /-- An `Option (SourceValue F × Heap F)` term. -/
  partial def block (ctx : Ctx F) (e : Expr F) (h : String) : M String := do
    let wrap (lines : List String) (last : String) : String :=
      if lines.isEmpty then last
      else if ctx.pairBind then
        lines.foldr (fun l acc => s!"({l}\n{ind acc})") last
      else "(do\n" ++ ind ("\n".intercalate (lines ++ [last])) ++ ")"
    match e with
    | .var _ | .literal _ | .global _ (some _) =>
      let (_, v, h') ← atom ctx e h
      return s!"some ({v}, {h'})"
    | .tuple es | .array es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"some ((.tuple {list vs} : SourceValue F), {h'})"
    | .repeat x n =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"some ((.tuple (List.replicate {n} {v}) : SourceValue F), {h'})"
    | .call name targs es =>
      let (ls, vs, h') ← atoms ctx es h
      let argsStr := if vs.isEmpty then "" else " " ++ " ".intercalate vs
      match plainCallee name targs with
      | some g =>
        if isFunction ctx g then
          if g != ctx.self && !ctx.isDefined g then
            throw s!"missing callee mirror {g}"
          return wrap ls s!"«{g}» k {h'}{argsStr}"
        else
          return wrap ls s!"mapCall {Target.source F}.tables {q g} {list vs} {h'}"
      | none =>
        match targs with
        | some [tArg] =>
          if !isFunction ctx name then throw s!"generic map call {name}"
          if name != ctx.self && !ctx.isDefined name then
            throw s!"missing callee mirror {name}"
          let tTerm := match ctx.typeParam with
            | none => ty tArg
            | some tp => if tArg == Ty.param tp then s!"t_{tp}" else s!"({ty tArg}.subst {ctx.typesTerm})"
          return wrap ls s!"«{name}» {tTerm} k {h'}{argsStr}"
        | _ => throw s!"generic call {name}"
    | .binary op l r =>
      let (ls, vs, h') ← atoms ctx [l, r] h
      return wrap ls s!"match evalBinOp {binOp op} {vs[0]!} {vs[1]!} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .load x =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match loadValue {h'} {v} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .index x i =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match projectValue {v} {i} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .project x i =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match projectValue {v} {i} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .slice x a b =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match sliceValue {v} {a} {opt toString b} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .member x f =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match memberValue {ctx.typesTerm} {fieldRef f} {v} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .neg x =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"match evalNeg {v} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .store x =>
      let (ls, v, h') ← atom ctx x h
      return wrap ls s!"some ((.ptr {v}.type {h'}.length : SourceValue F), {h'} ++ [{v}])"
    | .construct name targs ctor es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"some ((.construct (instanceName {ctx.typesTerm} {q name} {opt (fun ts => list (ts.map ty)) targs}) {q ctor} {list vs} : SourceValue F), {h'})"
    | .constructAs _ t ctor es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"some ((.construct (constructorName {ctx.typesTerm} {ty t}) {q ctor} {list vs} : SourceValue F), {h'})"
    | .record head es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"some ((.construct (constructorName {ctx.typesTerm} {ty head.type}) structConstructor (({recordHead head} : RecordHead).order {list vs} (.tuple [])) : SourceValue F), {h'})"
    | .update ps es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"match Update.value {ctx.typesTerm} {list (ps.map fun p => list (p.map updateStep))} {list vs} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .builtin op es =>
      let (ls, vs, h') ← atoms ctx es h
      return wrap ls s!"match Builtin.apply {builtin op} {list vs} with\n  | .ok z => some (z, {h'})\n  | .error _ => none"
    | .letValue p x b =>
      let (ls, v, h') ← atom ctx x h
      let rest ← block ctx b h'
      match p with
      | .bind n =>
        let stmt := if ctx.pairBind then s!"let {var n} := {v};" else s!"let {var n} := {v}"
        return wrap (ls ++ [stmt]) rest
      | .wildcard => return wrap ls rest
      | .tuple ps | .array ps =>
        let ns ← flatNames ps
        if ctx.pairBind then
          let chain := ns.foldr (fun y acc => s!"bindCons vs fun {y} vs =>\n{ind acc}") rest
          return wrap ls s!"matchTuple {ps.length} {v} (fun vs =>\n{ind chain})\n  (none)"
        else
          return wrap ls s!"match {v} with\n  | .tuple {list ns} =>\n{ind (ind rest)}\n  | _ => none"
      | .construct t c ps =>
        let ns ← flatNames ps
        let n ← fresh "e"
        return wrap ls (s!"match {v} with\n  | .construct {n} {q c} {list ns} =>\n" ++
          s!"    if {n} = constructorName {ctx.typesTerm} {ty t} then\n{ind (ind (ind rest))}\n    else none\n  | _ => none")
      | _ => throw "let pattern"
    | .matchValue x arms =>
      let (ls, v, h') ← atom ctx x h
      let mut chain := "none"
      for (p, b) in arms.reverse do
        let body ← block ctx b h'
        chain ← match p with
          | .literal c => pure s!"if {v} = .field {field c} then\n{ind body}\nelse\n{ind chain}"
          | .wildcard => pure body
          | .bind n => pure s!"(let {var n} := {v};\n{ind body})"
          | .construct t c ps => do
            let ns ← flatNames ps
            let onMatch := if ns.isEmpty then s!"(fun _ =>\n{ind body})"
              else s!"(fun\n  | {list ns} =>\n{ind (ind body)}\n  | _ => none)"
            pure s!"matchConstruct (constructorName {ctx.typesTerm} {ty t}) {q c} {ps.length} {v}\n{ind onMatch}\n{ind s!"({chain})"}"
          | .tuple ps => do
            if let .ok ns := (flatNames ps).run' 0 then
              let onMatch := if ns.isEmpty then s!"(fun _ =>\n{ind body})"
                else s!"(fun\n  | {list ns} =>\n{ind (ind body)}\n  | _ => none)"
              pure s!"matchTuple {ps.length} {v}\n{ind onMatch}\n{ind s!"({chain})"}"
            else match ps with
              | .literal c :: ps' =>
                if let .ok ns := (flatNames ps').run' 0 then
                  let onMatch := if ns.isEmpty then s!"(fun _ =>\n{ind body})"
                    else s!"(fun\n  | {list ns} =>\n{ind (ind body)}\n  | _ => none)"
                  pure s!"matchLitTuple {field c} {ps'.length} {v}\n{ind onMatch}\n{ind s!"({chain})"}"
                else
                  let (val, _) ← constPat ctx (.tuple ps)
                  pure s!"if {v} = {val} then\n{ind body}\nelse\n{ind chain}"
              | _ =>
                let (val, _) ← constPat ctx (.tuple ps)
                pure s!"if {v} = {val} then\n{ind body}\nelse\n{ind chain}"
          | p => do
            let (val, _) ← constPat ctx p
            pure s!"if {v} = {val} then\n{ind body}\nelse\n{ind chain}"
      return wrap ls chain
    | _ => throw "expression form"
end

/-! ### Scripts -/

/-- What the final step uses: fuel names and rewrite facts. -/
structure Facts where
  fuel : List String := []
  rw : List String := []

def rcasesList (ys : List String) : String :=
  ys.foldr (fun y acc => s!"_ | ⟨{y}, {acc}⟩") "_ | ⟨_, _⟩"

mutual
  partial def proveArgs (ctx : Ctx F) (es : List (Expr F)) (args : String) (fs : Facts)
      (k : Facts → M (List String)) : M (List String) := do
    match es with
    | [] => return [s!"obtain ⟨rfl, rfl⟩ := {args}.nil_inv"] ++ (← k fs)
    | e :: es =>
      let v ← fresh "v"; let vs ← fresh "vs"; let m ← fresh "m"; let d ← fresh "d"; let a ← fresh "args"
      return [s!"obtain ⟨{v}, {vs}, {m}, rfl, {d}, {a}⟩ := {args}.cons_inv"] ++
        (← prove ctx e d fs fun fs => proveArgs ctx es a fs k)

  partial def prove (ctx : Ctx F) (e : Expr F) (d : String) (fs : Facts)
      (k : Facts → M (List String)) : M (List String) := do
    match e with
    | .var _ =>
      let l ← fresh "l"
      return [s!"obtain ⟨{l}, rfl⟩ := {d}.var_inv", s!"simp at {l}", s!"subst {l}"] ++ (← k fs)
    | .literal _ => return [s!"obtain ⟨rfl, rfl⟩ := {d}.literal_inv"] ++ (← k fs)
    | .global n (some t) =>
      return [s!"obtain ⟨rfl, rfl⟩ := {d}.global_literal_inv (x := ({← constField ctx n t} : F)) " ++
        "(eq_of_isLiteral (by decide +kernel))"] ++ (← k fs)
    | .tuple es | .array es =>
      let vs ← fresh "vs"; let a ← fresh "args"
      let inv := match e with | .tuple _ => "tuple_inv" | _ => "array_inv"
      return [s!"obtain ⟨{vs}, {a}, rfl⟩ := {d}.{inv}"] ++ (← proveArgs ctx es a fs k)
    | .repeat x _ =>
      let p ← fresh "v"; let dp ← fresh "d"
      return [s!"obtain ⟨{p}, {dp}, rfl⟩ := {d}.repeat_inv"] ++ (← prove ctx x dp fs k)
    | .call name targs es =>
      let vs ← fresh "vs"; let m ← fresh "m"; let a ← fresh "args"; let c ← fresh "callee"
      return [s!"obtain ⟨{vs}, {m}, {a}, {c}⟩ := {d}.call_inv"] ++
        (← proveArgs ctx es a fs fun fs => do
          match plainCallee name targs with
          | some g =>
            let pre := [match targs with
              | none => s!"rw [instanceName_plain_none] at {c}"
              | _ => s!"rw [instanceName_plain_some] at {c}"]
            if isFunction ctx g then
              let kk ← fresh "k"; let hk ← fresh "hk"
              let lem := match ctx.givenIdxOf? g with
                | some i => s!"ih{i}"
                | none => s!"«{g}».of_eval" ++ String.join ((ctx.needs g).map fun n => s!" ih{ctx.givenIdxOf n}")
              let post := if ctx.self.startsWith "KernelKlimbs::" then
                [s!"try simp only [List.append_assoc, List.cons_append, List.nil_append] at {hk}"]
              else []
              return pre ++ [s!"obtain ⟨{kk}, {hk}⟩ := {lem} {c}"] ++ post ++
                (← k { fs with fuel := fs.fuel ++ [kk], rw := fs.rw ++ [s!"{hk} k' (by omega)"] })
            else
              let hm ← fresh "hm"
              return pre ++ [s!"have {hm} := {c}.map_row «{g}».none"] ++
                (← k { fs with rw := fs.rw ++ [hm] })
          | none =>
            match targs with
            | some [tArg] =>
              if !isFunction ctx name then throw s!"generic map call {name}"
              let pre := match ctx.typeParam with
                | none => [s!"rw [instanceName_some_one, Generic.Ty.subst_nil] at {c}"]
                | some tp =>
                  if tArg == Ty.param tp then [s!"rw [instanceName_some_one, subst_param_singleton] at {c}"]
                  else [s!"rw [instanceName_some_one] at {c}"]
              let kk ← fresh "k"; let hk ← fresh "hk"
              let lem := match ctx.givenIdxOf? name with
                | some i => s!"ih{i}"
                | none => s!"«{name}».of_eval" ++ String.join ((ctx.needs name).map fun n => s!" ih{ctx.givenIdxOf n}")
              return pre ++ [s!"obtain ⟨{kk}, {hk}⟩ := {lem} {c}"] ++
                (← k { fs with fuel := fs.fuel ++ [kk], rw := fs.rw ++ [s!"{hk} k' (by omega)"] })
            | _ => throw s!"generic call {name}")
    | .binary _ l r =>
      let x ← fresh "x"; let y ← fresh "y"; let m ← fresh "m"; let dl ← fresh "d"; let dr ← fresh "d"
      let op ← fresh "op"
      return [s!"obtain ⟨{x}, {y}, {m}, {dl}, {dr}, {op}⟩ := {d}.binary_inv"] ++
        (← prove ctx l dl fs fun fs => prove ctx r dr { fs with rw := fs.rw ++ [op] } k)
    | .load x =>
      let p ← fresh "p"; let dp ← fresh "d"; let ld ← fresh "ld"
      return [s!"obtain ⟨{p}, {dp}, {ld}⟩ := {d}.load_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [ld] } k)
    | .index x _ =>
      let p ← fresh "p"; let dp ← fresh "d"; let pr ← fresh "pr"
      return [s!"obtain ⟨{p}, {dp}, {pr}⟩ := {d}.index_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [pr] } k)
    | .project x _ =>
      let p ← fresh "p"; let dp ← fresh "d"; let pr ← fresh "pr"
      return [s!"obtain ⟨{p}, {dp}, {pr}⟩ := {d}.project_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [pr] } k)
    | .slice x _ _ =>
      let p ← fresh "p"; let dp ← fresh "d"; let sl ← fresh "sl"
      return [s!"obtain ⟨{p}, {dp}, {sl}⟩ := {d}.slice_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [sl] } k)
    | .member x _ =>
      let p ← fresh "p"; let dp ← fresh "d"; let mb ← fresh "mb"
      return [s!"obtain ⟨{p}, {dp}, {mb}⟩ := {d}.member_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [mb] } k)
    | .neg x =>
      let p ← fresh "p"; let dp ← fresh "d"; let ng ← fresh "ng"
      return [s!"obtain ⟨{p}, {dp}, {ng}⟩ := {d}.neg_inv"] ++
        (← prove ctx x dp { fs with rw := fs.rw ++ [ng] } k)
    | .store x =>
      let p ← fresh "v"; let m ← fresh "m"; let dp ← fresh "d"
      return [s!"obtain ⟨{p}, {m}, {dp}, rfl, rfl⟩ := {d}.store_inv"] ++ (← prove ctx x dp fs k)
    | .construct _ _ _ es =>
      let vs ← fresh "vs"; let a ← fresh "args"
      return [s!"obtain ⟨{vs}, {a}, rfl⟩ := {d}.construct_inv"] ++ (← proveArgs ctx es a fs k)
    | .constructAs _ _ _ es =>
      let vs ← fresh "vs"; let a ← fresh "args"
      return [s!"obtain ⟨{vs}, {a}, rfl⟩ := {d}.constructAs_inv"] ++ (← proveArgs ctx es a fs k)
    | .record _ es =>
      let vs ← fresh "vs"; let a ← fresh "args"
      return [s!"obtain ⟨{vs}, {a}, rfl⟩ := {d}.record_inv"] ++ (← proveArgs ctx es a fs k)
    | .update _ es =>
      let vs ← fresh "vs"; let a ← fresh "args"; let up ← fresh "up"
      return [s!"obtain ⟨{vs}, {a}, {up}⟩ := {d}.update_inv"] ++
        (← proveArgs ctx es a { fs with rw := fs.rw ++ [up] } k)
    | .builtin _ es =>
      let vs ← fresh "vs"; let a ← fresh "args"; let ap ← fresh "ap"
      return [s!"obtain ⟨{vs}, {a}, {ap}⟩ := {d}.builtin_inv"] ++
        (← proveArgs ctx es a { fs with rw := fs.rw ++ [ap] } k)
    | .letValue p x b =>
      let v ← fresh "v"; let m ← fresh "m"; let bs ← fresh "bs"; let dx ← fresh "d"
      let mt ← fresh "mt"; let db ← fresh "d"
      return [s!"obtain ⟨{v}, {m}, {bs}, {dx}, {mt}, {db}⟩ := {d}.letValue_inv"] ++
        (← prove ctx x dx fs fun fs => do
          let steps ← bindPattern p mt
          let (ls, fs) := match steps with
            | (ls, some hp) =>
              let extra := match x with | .var _ => [s!"try rw [{hp}] at {db}"] | _ => []
              (ls ++ extra, { fs with rw := fs.rw ++ [hp] })
            | (ls, none) => (ls, fs)
          return ls ++ (← prove ctx b db fs k))
    | .matchValue x arms =>
      let v ← fresh "v"; let m ← fresh "m"; let bs ← fresh "bs"; let body ← fresh "body"
      let dx ← fresh "d"; let sel ← fresh "sel"; let db ← fresh "d"
      return [s!"obtain ⟨{v}, {m}, {bs}, {body}, {dx}, {sel}, {db}⟩ := {d}.matchValue_inv"] ++
        (← prove ctx x dx fs fun fs => proveArms ctx arms sel db fs k)
    | _ => throw "expression form"

  partial def bindPattern (p : Pattern F) (mt : String) : M (List String × Option String) := do
    let finish := [s!"simp only [Except.ok.injEq, Option.some.injEq] at {mt}", s!"subst {mt}"]
    match p with
    | .bind _ => return ([s!"rw [matchPattern_bind] at {mt}"] ++ finish, none)
    | .wildcard => return ([s!"rw [matchPattern_wildcard] at {mt}"] ++ finish, none)
    | .tuple ps | .array ps | .construct _ _ ps =>
      let _ ← flatNames ps
      let inv := match p with
        | .tuple _ => "matchPattern_tuple_inv" | .array _ => "matchPattern_array_inv"
        | _ => "matchPattern_construct_inv"
      let ys ← fresh "ys"; let hp ← fresh "hp"; let hl ← fresh "hl"; let ml ← fresh "ml"
      let mut names := []
      for _ in ps do names := names ++ [← fresh "y"]
      return ([s!"obtain ⟨{ys}, {hp}, {hl}, {ml}⟩ := {inv} {mt}",
        s!"rcases {ys} with {rcasesList names} <;> simp at {hl}",
        s!"try simp only [Value.tuple.injEq, List.cons.injEq, and_true] at {hp}",
        s!"simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at {ml}",
        s!"subst {ml}"], some hp)
    | _ => throw "let pattern"

  partial def proveArms (ctx : Ctx F) (arms : List (Pattern F × Expr F)) (sel db : String) (fs : Facts)
      (k : Facts → M (List String)) : M (List String) := do
    let bullet (ls : List String) : List String := match ls with
      | [] => []
      | l :: ls => ("· " ++ l) :: ls.map ("  " ++ ·)
    match arms with
    | [] => return [s!"simp [SourceSemantics.selectArm] at {sel}"]
    | (.wildcard, b) :: _ =>
      return [s!"obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv {sel}"] ++ (← prove ctx b db fs k)
    | (.bind _, b) :: _ =>
      return [s!"obtain ⟨rfl, rfl⟩ := selectArm_bind_inv {sel}"] ++ (← prove ctx b db fs k)
    | (.literal _, b) :: rest =>
      let hc ← fresh "hc"; let sel' ← fresh "sel"
      let first ← prove ctx b db { fs with rw := fs.rw ++ [hc] } k
      let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
      return [s!"rcases selectArm_literal_inv {sel} with ⟨{hc}, rfl, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
        bullet first ++ bullet second
    | (.construct _ _ ps, b) :: rest =>
      let _ ← flatNames ps
      let ys ← fresh "ys"; let hp ← fresh "hp"; let hl ← fresh "hl"; let ml ← fresh "ml"
      let hc ← fresh "hc"; let sel' ← fresh "sel"
      let mut names := []
      for _ in ps do names := names ++ [← fresh "y"]
      let first ← prove ctx b db { fs with rw := fs.rw ++ [hp] } k
      let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
      let second := s!"dsimp only [List.length] at {hc}" :: second
      let setup := [
        s!"rcases {ys} with {rcasesList names} <;> simp at {hl}",
        s!"simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at {ml}",
        s!"subst {ml}",
        s!"try rw [{hp}] at {db}"]
      return [s!"rcases selectArm_construct_inv (by trivial) {sel} with ⟨{ys}, {hp}, {hl}, {ml}, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
        bullet (setup ++ first) ++ bullet second
    | (.tuple ps, b) :: rest =>
      if (flatNames ps).run' 0 |>.isOk then
        let ys ← fresh "ys"; let hp ← fresh "hp"; let hl ← fresh "hl"; let ml ← fresh "ml"
        let hc ← fresh "hc"; let sel' ← fresh "sel"
        let mut names := []
        for _ in ps do names := names ++ [← fresh "y"]
        let first ← prove ctx b db { fs with rw := fs.rw ++ [hp] } k
        let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
        let second := s!"dsimp only [List.length] at {hc}" :: second
        let setup := [
          s!"rcases {ys} with {rcasesList names} <;> simp at {hl}",
          s!"try simp only [Value.tuple.injEq, List.cons.injEq, and_true] at {hp}",
          s!"simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at {ml}",
          s!"subst {ml}",
          s!"try rw [{hp}] at {db}"]
        return [s!"rcases selectArm_tuple_inv (by trivial) {sel} with ⟨{ys}, {hp}, {hl}, {ml}, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
          bullet (setup ++ first) ++ bullet second
      else match ps with
        | .literal _ :: ps' =>
          if (flatNames ps').run' 0 |>.isOk then
            let ys ← fresh "ys"; let hp ← fresh "hp"; let hl ← fresh "hl"; let ml ← fresh "ml"
            let hc ← fresh "hc"; let sel' ← fresh "sel"
            let mut names := []
            for _ in ps' do names := names ++ [← fresh "y"]
            let first ← prove ctx b db { fs with rw := fs.rw ++ [hp] } k
            let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
            let second := s!"dsimp only [List.length] at {hc}" :: second
            let setup := [
              s!"rcases {ys} with {rcasesList names} <;> simp at {hl}",
              s!"try simp only [Value.tuple.injEq, List.cons.injEq, and_true] at {hp}",
              s!"simp [matchListWith, matchPattern_bind, matchPattern_wildcard, bind, Except.bind, pure, Except.pure] at {ml}",
              s!"subst {ml}",
              s!"try rw [{hp}] at {db}"]
            return [s!"rcases selectArm_litTuple_inv (by trivial) {sel} with ⟨{ys}, {hp}, {hl}, {ml}, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
              bullet (setup ++ first) ++ bullet second
          else
            let (_, hpat) ← constPat ctx (.tuple ps)
            let hc ← fresh "hc"; let sel' ← fresh "sel"
            let first ← prove ctx b db { fs with rw := fs.rw ++ [hc] } k
            let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
            return [s!"rcases selectArm_const_inv {sel} ({hpat}) with ⟨{hc}, rfl, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
              bullet first ++ bullet second
        | _ =>
          let (_, hpat) ← constPat ctx (.tuple ps)
          let hc ← fresh "hc"; let sel' ← fresh "sel"
          let first ← prove ctx b db { fs with rw := fs.rw ++ [hc] } k
          let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
          return [s!"rcases selectArm_const_inv {sel} ({hpat}) with ⟨{hc}, rfl, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
            bullet first ++ bullet second
    | (p, b) :: rest =>
      let (_, hpat) ← constPat ctx p
      let hc ← fresh "hc"; let sel' ← fresh "sel"
      let first ← prove ctx b db { fs with rw := fs.rw ++ [hc] } k
      let second ← proveArms ctx rest sel' db { fs with rw := fs.rw ++ [hc] } k
      return [s!"rcases selectArm_const_inv {sel} ({hpat}) with ⟨{hc}, rfl, rfl⟩ | ⟨{hc}, {sel'}⟩"] ++
        bullet first ++ bullet second
end

def finalStep (F : Type) [Target F] (f : String) (fs : Facts) : List String :=
  let fuel := if fs.fuel.isEmpty then "1" else " + ".intercalate fs.fuel ++ " + 1"
  let unfolds := (((Target.mirrorOverrides F).lookup f).map (·.2)).getD []
  let extra := String.join (unfolds.map (", " ++ ·))
  [s!"refine ⟨{fuel}, fun k hk => ?_⟩",
   "obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩",
   s!"simp (config := \{ decide := true, maxSteps := 10000000 }) only [mirror_eval, bind, Option.bind, pure, Pure.pure, «{f}»{extra}{String.join (fs.rw.map (", " ++ ·))}]"]

/-- Whether a body contains `.hint`. -/
partial def hasHint : Expr F → Bool
  | .hint _ _ _ => true
  | .tuple es | .array es | .builtin _ es | .update _ es | .record _ es | .construct _ _ _ es
  | .constructAs _ _ _ es | .call _ _ es => es.any hasHint
  | .letValue _ x b | .binary _ x b => hasHint x || hasHint b
  | .matchValue x arms => hasHint x || arms.any (hasHint ·.2)
  | .member x _ | .repeat x _ | .index x _ | .slice x _ _ | .project x _ | .store x | .load x
  | .neg x | .control _ x => hasHint x
  | _ => false

/-- The mirror of one function. -/
def mirrorDef (ctx : Ctx F) (f : Function F) : M String := do
  if let some (text, _) := (Target.mirrorOverrides F).lookup f.name then
    return s!"/-- The mirror of `{f.name}`. -/\n" ++ text
  if f.typeParams.length > 1 then
    throw "multiple type parameters"
  let tParamDecl := match f.typeParams with
    | [tp] => s!" (t_{tp} : Generic.Ty)"
    | _ => ""
  let ps := f.params.map (var ·.1)
  let body ← block ctx f.body "h"
  let argTys := String.join (f.params.map fun _ => "SourceValue F → ")
  return s!"/-- The mirror of `{f.name}`. -/\ndef «{f.name}»{tParamDecl} : Nat → Heap F → {argTys}Option (SourceValue F × Heap F)\n" ++
    s!"  | 0, _{String.join (f.params.map fun _ => ", _")} => none\n" ++
    s!"  | k + 1, h{String.join (ps.map (", " ++ ·))} =>\n{ind (ind body)}\n"

/-- **What a mirror lemma says**: every derivation of the function is a run of
its mirror at every large enough fuel. -/
def completeDef (f : Function F) : String :=
  let ps := f.params.map (var ·.1)
  let psArgs := if ps.isEmpty then "" else " " ++ " ".intercalate ps
  let binders := if ps.isEmpty then "" else s!"\{{" ".intercalate ps} : SourceValue F} "
  match f.typeParams with
  | [tp] =>
    s!"/-- Every derivation of `{f.name}` is a run of its mirror. -/\n" ++
    s!"abbrev «{f.name}».Complete : Prop :=\n" ++
    s!"  ∀ \{t_{tp} : Generic.Ty} {binders}\{h h' : Heap F} \{r : SourceValue F},\n" ++
    s!"    EvalFn W (Instance.mk {q f.name} [t_{tp}]).symbol {list ps} h r h' → ∃ k0, ∀ k ≥ k0, «{f.name}» t_{tp} k h{psArgs} = some (r, h')\n"
  | _ =>
    s!"/-- Every derivation of `{f.name}` is a run of its mirror. -/\n" ++
    s!"abbrev «{f.name}».Complete : Prop :=\n" ++
    s!"  ∀ {binders}\{h h' : Heap F} \{r : SourceValue F},\n" ++
    s!"    EvalFn W {q f.name} {list ps} h r h' → ∃ k0, ∀ k ≥ k0, «{f.name}» k h{psArgs} = some (r, h')\n"

/-- The lemma of one function. -/
def mirrorLemma (ctx : Ctx F) (f : Function F) : M String := do
  let ps := f.params.map (var ·.1)
  let script ← prove ctx f.body "body" {} fun fs => pure (finalStep F f.name fs)
  let ihs := String.join ((ctx.needs f.name).map fun g => s!" (ih{ctx.givenIdxOf g} : «{g}».Complete)")
  let leanName := functionConst F f.name
  let fnDefs := leanName
  let (intros, lookupThm) := match f.typeParams with
    | [tp] => (s!"t_{tp}" :: ps ++ ["h", "h'", "r", "ev"], s!"(«{f.name}».lookup t_{tp})")
    | _ => (ps ++ ["h", "h'", "r", "ev"], s!"{leanName}.lookup")
  return s!"theorem «{f.name}».of_eval{ihs} : «{f.name}».Complete := by\n" ++
    s!"  intro {" ".intercalate intros}\n" ++
    s!"  have body := ev.function_inv {lookupThm}\n" ++
    s!"    (by simp [{fnDefs}, ControlLower.hasControl])\n" ++
    s!"  simp only [{fnDefs}] at body\n" ++
    "\n".intercalate (script.map ("  " ++ ·)) ++ "\n"

/-- The calls of a body: functions and maps. -/
partial def calls : Expr F → List String
  | .call n _ es => n :: es.flatMap calls
  | .tuple es | .array es | .builtin _ es | .update _ es | .record _ es | .construct _ _ _ es
  | .constructAs _ _ _ es => es.flatMap calls
  | .letValue _ x b | .binary _ x b => calls x ++ calls b
  | .matchValue x arms => calls x ++ arms.flatMap (calls ·.2)
  | .member x _ | .repeat x _ | .index x _ | .slice x _ _ | .project x _ | .store x | .load x
  | .hint _ x _ | .neg x | .control _ x => calls x
  | _ => []

/-- Allocation-free dry-run check matching `constField`. -/
def checkConstField (ctx : Ctx F) (n : String) (t : Ty) : Except String Unit :=
  match ctx.src.world.constant n (t.subst []) with
  | .ok (.literal _) => .ok ()
  | _ => .error s!"const {n} is not a literal"

/-- Allocation-free dry-run check matching `flatNames`. -/
def checkFlatNames (ps : List (Pattern F)) : Except String Unit :=
  ps.forM fun p => match flatName p with
    | some _ => .ok ()
    | none => .error "nested pattern"

/-- Allocation-free dry-run check matching `constPat`. -/
partial def checkConstPat (ctx : Ctx F) : Pattern F → Except String Unit
  | .literal _ => .ok ()
  | .global n (some t) => checkConstField ctx n t
  | .tuple ps | .array ps => ps.forM (checkConstPat ctx)
  | _ => .error "match arm pattern"

/-- Allocation-free dry-run check matching `block` (same checks and order). -/
partial def checkBlock (ctx : Ctx F) : Expr F → Except String Unit
  | .var _ | .literal _ => .ok ()
  | .global n (some t) => checkConstField ctx n t
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es
  | .record _ es | .update _ es | .builtin _ es => es.forM (checkBlock ctx)
  | .repeat x _ | .load x | .index x _ | .project x _ | .slice x _ _
  | .member x _ | .neg x | .store x => checkBlock ctx x
  | .binary _ l r => do checkBlock ctx l; checkBlock ctx r
  | .call name targs es => do
    es.forM (checkBlock ctx)
    match plainCallee name targs with
    | some g =>
      if isFunction ctx g && g != ctx.self && !ctx.isDefined g then
        throw s!"missing callee mirror {g}"
    | none =>
      match targs with
      | some [_] =>
        if !isFunction ctx name then throw s!"generic map call {name}"
        if name != ctx.self && !ctx.isDefined name then
          throw s!"missing callee mirror {name}"
      | _ => throw s!"generic call {name}"
  | .letValue p x b => do
    checkBlock ctx x
    checkBlock ctx b
    match p with
    | .bind _ | .wildcard => .ok ()
    | .tuple ps | .array ps | .construct _ _ ps => checkFlatNames ps
    | _ => throw "let pattern"
  | .matchValue x arms => do
    checkBlock ctx x
    for (p, b) in arms.reverse do
      checkBlock ctx b
      match p with
      | .literal _ | .wildcard | .bind _ => pure ()
      | .construct _ _ ps => checkFlatNames ps
      | .tuple ps =>
        if (checkFlatNames ps).isOk then pure ()
        else match ps with
          | .literal _ :: ps' =>
            if (checkFlatNames ps').isOk then pure ()
            else checkConstPat ctx (.tuple ps)
          | _ => checkConstPat ctx (.tuple ps)
      | p => checkConstPat ctx p
  | _ => throw "expression form"

/-- Allocation-free dry-run check matching `mirrorDef`. -/
def checkMirrorDef (ctx : Ctx F) (f : Function F) : Except String Unit := do
  if ((Target.mirrorOverrides F).lookup f.name).isSome then return ()
  if f.typeParams.length > 1 then throw "multiple type parameters"
  checkBlock ctx f.body

/-- Allocation-free dry-run check matching `bindPattern`. -/
def checkBindPattern : Pattern F → Except String Unit
  | .bind _ | .wildcard => .ok ()
  | .tuple ps | .array ps | .construct _ _ ps => checkFlatNames ps
  | _ => .error "let pattern"

mutual
  /-- Allocation-free dry-run check matching `prove`. -/
  partial def checkProve (ctx : Ctx F) : Expr F → Except String Unit
    | .var _ | .literal _ => .ok ()
    | .global n (some t) => checkConstField ctx n t
    | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es
    | .record _ es | .update _ es | .builtin _ es => es.forM (checkProve ctx)
    | .repeat x _ | .load x | .index x _ | .project x _ | .slice x _ _
    | .member x _ | .neg x | .store x => checkProve ctx x
    | .binary _ l r => do checkProve ctx l; checkProve ctx r
    | .call name targs es => do
      es.forM (checkProve ctx)
      match plainCallee name targs with
      | some _ => pure ()
      | none =>
        match targs with
        | some [_] => if !isFunction ctx name then throw s!"generic map call {name}"
        | _ => throw s!"generic call {name}"
    | .letValue p x b => do
      checkProve ctx x
      checkBindPattern p
      checkProve ctx b
    | .matchValue x arms => do
      checkProve ctx x
      checkProveArms ctx arms
    | _ => throw "expression form"

  partial def checkProveArms (ctx : Ctx F) : List (Pattern F × Expr F) → Except String Unit
    | [] => .ok ()
    | (.wildcard, b) :: _ | (.bind _, b) :: _ => checkProve ctx b
    | (.literal _, b) :: rest => do checkProve ctx b; checkProveArms ctx rest
    | (.construct _ _ ps, b) :: rest => do
      checkFlatNames ps; checkProve ctx b; checkProveArms ctx rest
    | (.tuple ps, b) :: rest => do
      if (checkFlatNames ps).isOk then
        checkProve ctx b; checkProveArms ctx rest
      else match ps with
        | .literal _ :: ps' =>
          if (checkFlatNames ps').isOk then
            checkProve ctx b; checkProveArms ctx rest
          else do
            checkConstPat ctx (.tuple ps); checkProve ctx b; checkProveArms ctx rest
        | _ => do
          checkConstPat ctx (.tuple ps); checkProve ctx b; checkProveArms ctx rest
    | (p, b) :: rest => do
      checkConstPat ctx p; checkProve ctx b; checkProveArms ctx rest
end

/-- Allocation-free dry-run check matching `mirrorLemma`. -/
def checkMirrorLemma (ctx : Ctx F) (f : Function F) : Except String Unit :=
  checkProve ctx f.body

end Mirror

private def dedupStrings (xs : List String) : List String := Id.run do
  let mut seen : Std.HashSet String := ∅
  let mut out : Array String := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

private def buildFnMap (prog : Program F) : Std.HashMap String (Function F) := Id.run do
  let mut m : Std.HashMap String (Function F) := ∅
  for f in prog.functions do
    if !m.contains f.name then m := m.insert f.name f
  return m

private def closureWith (fnMap : Std.HashMap String (Function F))
    (callsCache : Std.HashMap String (List String)) (roots : List String) :
    List String × List String × Std.HashMap String (List String) := Id.run do
  let mut cache := callsCache
  let mut orderArr : Array String := #[]
  let mut orderSet : Std.HashSet String := ∅
  let mut mapsArr : Array String := #[]
  let mut mapsSet : Std.HashSet String := ∅
  let mut stack : List (String × Bool) := roots.reverse.map (·, false)
  let mut seen : Std.HashSet String := ∅
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (n, done) :: rest =>
      stack := rest
      if done then
        if !orderSet.contains n then
          orderSet := orderSet.insert n
          orderArr := orderArr.push n
      else if !seen.contains n then
        seen := seen.insert n
        match fnMap.get? n with
        | none =>
          if !mapsSet.contains n then
            mapsSet := mapsSet.insert n
            mapsArr := mapsArr.push n
        | some f =>
          stack := (n, true) :: stack
          let cs ← match cache.get? n with
            | some cs => pure cs
            | none =>
              let cs := dedupStrings (Mirror.calls f.body)
              cache := cache.insert n cs
              pure cs
          for c in cs do
            if c != n && !seen.contains c then stack := (c, false) :: stack
  return (orderArr.toList, mapsArr.toList, cache)

/-- The functions and maps reachable from `roots`, callees first. -/
def closure (prog : Program F) (roots : List String) : List String × List String :=
  let (order, maps, _) := closureWith (buildFnMap prog) ∅ roots
  (order, maps)

private structure MirrorAnalysis (F : Type) where
  fnMap : Std.HashMap String (Function F)
  fnSet : Std.HashSet String
  priorOrder : List String
  priorOrderSet : Std.HashSet String
  thisOrder : List String
  order : List String
  maps : List String
  recursive : List String
  recSet : Std.HashSet String
  recIdx : Std.HashMap String Nat
  sccId : Std.HashMap String Nat
  sccInOrder : Std.HashMap Nat (Array String)
  needs : String → List String

/-- Single-pass $O(V + E)$ call-graph, SCC, and recursive-dependency analysis for `mirrors`
and `canMirror`, preserving the exact topological order and semantics of the original closure. -/
private def analyzeMirrors (prog : Program F) (priorRoots roots : List String) :
    MirrorAnalysis F := Id.run do
  let fnMap := buildFnMap prog
  let mut fnSet : Std.HashSet String := ∅
  for f in prog.functions do
    fnSet := fnSet.insert f.name
  let (priorOrder, priorMaps, cache1) := closureWith fnMap ∅ priorRoots
  let (thisOrder, thisMaps, callsMap) := closureWith fnMap cache1 roots
  let priorOrderSet : Std.HashSet String := priorOrder.foldl (·.insert ·) ∅
  let priorMapsSet : Std.HashSet String := priorMaps.foldl (·.insert ·) ∅
  let order := priorOrder ++ thisOrder.filter (!priorOrderSet.contains ·)
  let maps := thisMaps.filter (!priorMapsSet.contains ·)
  let orderSet : Std.HashSet String := order.foldl (·.insert ·) ∅
  -- Build reverse adjacency list on the function subgraph `order`
  let mut radj : Std.HashMap String (Array String) := ∅
  for u in order do
    for v in callsMap.getD u [] do
      if orderSet.contains v then
        radj := radj.insert v ((radj.getD v #[]).push u)
  -- Kosaraju pass 1: iterative forward DFS to compute finish order
  let mut visited1 : Std.HashSet String := ∅
  let mut finishOrder : Array String := #[]
  for start in order do
    if !visited1.contains start then
      let mut st : List (String × Bool) := [(start, false)]
      while !st.isEmpty do
        match st with
        | [] => break
        | (u, done) :: rest =>
          st := rest
          if done then
            finishOrder := finishOrder.push u
          else if !visited1.contains u then
            visited1 := visited1.insert u
            st := (u, true) :: st
            for v in callsMap.getD u [] do
              if orderSet.contains v && !visited1.contains v then
                st := (v, false) :: st
  -- Kosaraju pass 2: iterative reverse DFS in decreasing finish-time order.
  -- Whenever `u -> v` across distinct SCCs, `sccId[u] < sccId[v]`, so reverse SCC index order
  -- visits callees before callers.
  let mut visited2 : Std.HashSet String := ∅
  let mut sccs : Array (Array String) := #[]
  let mut sccId : Std.HashMap String Nat := ∅
  for idx in [0:finishOrder.size] do
    let start := finishOrder[finishOrder.size - 1 - idx]!
    if !visited2.contains start then
      let cid := sccs.size
      let mut comp : Array String := #[]
      let mut st : List String := [start]
      visited2 := visited2.insert start
      while !st.isEmpty do
        match st with
        | [] => break
        | u :: rest =>
          st := rest
          comp := comp.push u
          sccId := sccId.insert u cid
          for v in radj.getD u #[] do
            if !visited2.contains v then
              visited2 := visited2.insert v
              st := v :: st
      sccs := sccs.push comp
  -- Non-prior members of each SCC, preserved in `order`'s exact order
  let mut sccInOrder : Std.HashMap Nat (Array String) := ∅
  for m in order do
    if !priorOrderSet.contains m then
      let cid := sccId.getD m 0
      sccInOrder := sccInOrder.insert cid ((sccInOrder.getD cid #[]).push m)
  -- Recursive, mutually recursive, and hint functions (in `order`'s exact order)
  let mut recArr : Array String := #[]
  let mut recSet : Std.HashSet String := ∅
  let mut recIdx : Std.HashMap String Nat := ∅
  for n in order do
    if let some f := fnMap.get? n then
      let cid := sccId.getD n 0
      let inCycle := (sccs[cid]!.size > 1) || (callsMap.getD n []).contains n
      if Mirror.hasHint f.body || inCycle then
        recIdx := recIdx.insert n recArr.size
        recSet := recSet.insert n
        recArr := recArr.push n
  -- Propagate recursive reachability bitsets bottom-up over the SCC DAG (callees first)
  let numWords := (recArr.size + 63) / 64
  let mut sccBits : Array (Array UInt64) := Array.replicate sccs.size (Array.replicate numWords 0)
  if numWords > 0 then
    for step in [0:sccs.size] do
      let cid := sccs.size - 1 - step
      let mut bits := Array.replicate numWords (0 : UInt64)
      for u in sccs[cid]! do
        if let some ri := recIdx.get? u then
          let w := ri / 64
          bits := bits.set! w (bits[w]! ||| ((1 : UInt64) <<< (ri % 64).toUInt64))
        for v in callsMap.getD u [] do
          if let some vcid := sccId.get? v then
            if vcid != cid then
              let vbits := sccBits[vcid]!
              for w in [0:numWords] do
                bits := bits.set! w (bits[w]! ||| vbits[w]!)
      sccBits := sccBits.set! cid bits
  let needs (n : String) : List String :=
    if numWords == 0 then []
    else match sccId.get? n with
      | none => []
      | some cid => Id.run do
        let bits := sccBits[cid]!
        let mut out : Array String := #[]
        for w in [0:numWords] do
          let word := bits[w]!
          if word != 0 then
            let base := w * 64
            let limit := min 64 (recArr.size - base)
            for b in [0:limit] do
              if (word &&& ((1 : UInt64) <<< b.toUInt64)) != 0 then
                let g := recArr[base + b]!
                if g != n then out := out.push g
        return out.toList
  return {
    fnMap, fnSet, priorOrder, priorOrderSet, thisOrder, order, maps,
    recursive := recArr.toList, recSet, recIdx, sccId, sccInOrder, needs
  }

private partial def joinRange (chunks : Array String) (lo hi : Nat) : String :=
  if hi ≤ lo then ""
  else if lo + 1 == hi then chunks[lo]!
  else
    let mid := lo + (hi - lo) / 2
    joinRange chunks lo mid ++ joinRange chunks mid hi

private def concatChunks (chunks : Array String) : String :=
  joinRange chunks 0 chunks.size

/-- Lightweight dry-run of `mirrors`: returns the exact same per-function report as
`(mirrors src priorRoots roots).2` without rendering mirror definitions or proof scripts. -/
def canMirror (src : Aiur.Generic.Source F) (priorRoots roots : List String) : List String := Id.run do
  let prog := src.program
  let a := analyzeMirrors prog priorRoots roots
  let mut report : Array String := #[]
  let mut definedSet : Std.HashSet String := a.priorOrderSet
  for n in a.order do
    if a.priorOrderSet.contains n then continue
    let scc := a.sccInOrder.getD (a.sccId.getD n 0) #[]
    if scc.size > 1 then
      if scc.back? != some n then continue
      let definedSet' := scc.foldl (·.insert ·) definedSet
      let mut ok := true
      for m in scc do
        let some fm := a.fnMap.get? m | continue
        let ctx : Mirror.Ctx F := {
          prog, src, given := a.recursive, needs := a.needs,
          fnSet := some a.fnSet, definedSet := some definedSet', givenIdx := some a.recIdx,
          self := m,
          typeParam := if fm.typeParams.length == 1 then fm.typeParams.head? else none
        }
        match Mirror.checkMirrorDef ctx fm with
        | .error e =>
          report := report.push s!"{m}: no mirror ({e})"
          ok := false
        | .ok () =>
          report := report.push s!"{m}: mirror only (mutual recursive)"
      if ok then definedSet := definedSet'
      continue
    let some f := a.fnMap.get? n | continue
    let ctx : Mirror.Ctx F := {
      prog, src, given := a.recursive, needs := a.needs,
      fnSet := some a.fnSet, definedSet := some definedSet, givenIdx := some a.recIdx,
      self := n,
      typeParam := if f.typeParams.length == 1 then f.typeParams.head? else none
    }
    match Mirror.checkMirrorDef ctx f with
    | .error e => report := report.push s!"{n}: no mirror ({e})"
    | .ok () =>
      definedSet := definedSet.insert n
      if a.recSet.contains n then
        report := report.push s!"{n}: mirror only (recursive)"
      else match Mirror.checkMirrorLemma ctx f with
        | .error e => report := report.push s!"{n}: mirror only ({e})"
        | .ok () => report := report.push s!"{n}: mirror and lemma"
  return report.toList

/-- **The mirrors of a closure**: the functions reachable from `roots` (excluding
those already derived from `priorRoots`), callees first, each with its mirror, and
a lemma where the deriver handles it; with the report of what each function got.

The first derivation of a program (`priorRoots` empty) also declares the world `W` and
the simp set of the mirror lemmas. The declarations are stated in `Target.mirrors`, about the program's
lookup facts (`Derive.Lookup`); `Aiur.Generic.Refinement.Mirror` is to be imported where
they are elaborated. -/
def mirrors (src : Aiur.Generic.Source F) (priorRoots roots : List String) :
    String × List String := Id.run do
  let prog := src.program
  let source := Target.source F
  let program := Target.program F
  let a := analyzeMirrors prog priorRoots roots
  let mut fnIdxMap : Std.HashMap String Nat := ∅
  for (f, idx) in prog.functions.zipIdx do
    if !fnIdxMap.contains f.name then fnIdxMap := fnIdxMap.insert f.name idx
  let mut mapIdxMap : Std.HashMap String Nat := ∅
  for (m, idx) in prog.maps.zipIdx do
    if !mapIdxMap.contains m.name then mapIdxMap := mapIdxMap.insert m.name idx
  let worldDecl := if priorRoots.isEmpty then
      s!"/-- The prepared source's world. -/\nabbrev W : World F := {source}.world\n\n" ++
      "attribute [mirror_eval]\n" ++
      "  ite_true ite_false eq_self and_true true_and and_false false_and\n" ++
      "  Value.field.injEq Value.tuple.injEq List.cons.injEq\n" ++
      "  List.length_cons List.length_nil List.length_append Nat.add_zero\n" ++
      "  List.append_assoc List.cons_append List.nil_append List.append_nil\n" ++
      "  matchConstruct_construct matchTuple_tuple matchLitTuple_tuple_field\n" ++
      "  bindOk_ok bindOk_error bindCons_cons bindCons_nil Option.map_some\n" ++
      "  instanceName_plain_some instanceName_plain_none\n\n"
    else ""
  -- `bindPair` is declared with the first mirror that sequences with it
  let pairBind (ns : List String) : Bool := ns.any (Target.mirrorPairBind F).contains
  let pairDecl := if pairBind a.thisOrder && !pairBind a.priorOrder then
      "def bindPair {α β γ : Type} (x : Option (α × β)) (f : α → β → Option γ) : Option γ :=\n" ++
      "  match x with\n  | some (a, b) => f a b\n  | none => none\n\n" ++
      "@[simp, mirror_eval] theorem bindPair_some {α β γ : Type} (a : α) (b : β) (f : α → β → Option γ) :\n" ++
      "    bindPair (some (a, b)) f = f a b := rfl\n\n" ++
      "@[simp, mirror_eval] theorem bindPair_none {α β γ : Type} (f : α → β → Option γ) :\n" ++
      "    bindPair (none : Option (α × β)) f = none := rfl\n\n" ++
      "@[congr] theorem bindPair_congr {α β γ : Type} {x x' : Option (α × β)}\n" ++
      "    (f : α → β → Option γ) (hx : x = x') :\n" ++
      "    bindPair x f = bindPair x' f := by\n  rw [hx]\n\n"
    else ""
  let mut outChunks : Array String := #[
    s!"namespace {Target.mirrors F}\n\nset_option maxRecDepth 100000\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\nset_option maxHeartbeats 4000000\n\n" ++
    s!"open Aiur Aiur.Generic Aiur.Generic.SourceSemantics\nopen {Target.fieldNamespace F} (F)\n\n" ++ worldDecl ++ pairDecl
  ]
  let mut report : Array String := #[]
  for m in a.maps do
    let idx := mapIdxMap.getD m prog.maps.length
    outChunks := outChunks.push (s!"theorem «{m}».none : {source}.program.sourceFunction? {q m} = none :=\n" ++
      s!"  Program.sourceFunction?_of_key\n    ({program}.mapKeys_fresh _ (List.getElem_mem (l := {program}.maps) (n := {idx}) (by decide)))\n" ++
      "    (head_ne_of_bytes (by decide +kernel))\n\n")
  let mut definedSet : Std.HashSet String := a.priorOrderSet
  for n in a.order do
    if a.priorOrderSet.contains n then continue
    let scc := a.sccInOrder.getD (a.sccId.getD n 0) #[]
    if scc.size > 1 then
      if scc.back? != some n then continue
      let definedSet' := scc.foldl (·.insert ·) definedSet
      let mut defs : Array String := #[]
      let mut completes : Array String := #[]
      let mut ok := true
      for m in scc do
        let some fm := a.fnMap.get? m | continue
        let ctx : Mirror.Ctx F := {
          prog, src, given := a.recursive, needs := a.needs,
          fnSet := some a.fnSet, definedSet := some definedSet', givenIdx := some a.recIdx,
          self := m,
          typeParam := if fm.typeParams.length == 1 then fm.typeParams.head? else none
        }
        match (Mirror.mirrorDef ctx fm).run' 0 with
        | .error e =>
          report := report.push s!"{m}: no mirror ({e})"
          ok := false
        | .ok d =>
          defs := defs.push (d ++ "termination_by structural k => k\n")
          completes := completes.push (Mirror.completeDef fm)
          report := report.push s!"{m}: mirror only (mutual recursive)"
      if ok then
        definedSet := definedSet'
        outChunks := outChunks.push ("mutual\n\n" ++ "\n".intercalate defs.toList ++ "\nend\n\n" ++
          "\n".intercalate completes.toList ++ "\n")
      continue
    let some f := a.fnMap.get? n | continue
    let ctx : Mirror.Ctx F := {
      prog, src, given := a.recursive, needs := a.needs,
      fnSet := some a.fnSet, definedSet := some definedSet, givenIdx := some a.recIdx,
      self := n,
      typeParam := if f.typeParams.length == 1 then f.typeParams.head? else none
    }
    match (Mirror.mirrorDef ctx f).run' 0 with
    | .error e => report := report.push s!"{n}: no mirror ({e})"
    | .ok d =>
      definedSet := definedSet.insert n
      if let [tp] := f.typeParams then
        let idx := fnIdxMap.getD n prog.functions.length
        outChunks := outChunks.push (s!"theorem «{n}».lookup (t_{tp} : Generic.Ty) :\n" ++
          s!"    {source}.program.sourceFunction? (Instance.mk {q n} [t_{tp}]).symbol =\n" ++
          s!"      some \{ types := [({q tp}, t_{tp})],\n" ++
          s!"             params := {functionConst F n}.params.map fun (p, pt) => (p, (pt.subst [({q tp}, t_{tp})]).toCore),\n" ++
          s!"             body := {functionConst F n}.body } :=\n" ++
          s!"  Program.sourceFunction?_of_mem_one (f := {functionConst F n}) {program}.functionNames_nodup\n" ++
          s!"    (List.getElem_mem (l := {program}.functions) (n := {idx}) (by decide +kernel)) rfl t_{tp}\n\n")
      outChunks := outChunks.push (d ++ "\n" ++ Mirror.completeDef f ++ "\n")
      if a.recSet.contains n then
        report := report.push s!"{n}: mirror only (recursive)"
      else match (Mirror.mirrorLemma ctx f).run' 0 with
        | .error e => report := report.push s!"{n}: mirror only ({e})"
        | .ok l =>
          outChunks := outChunks.push (l ++ "\n")
          report := report.push s!"{n}: mirror and lemma"
  outChunks := outChunks.push s!"end {Target.mirrors F}\n"
  return (concatChunks outChunks, report.toList)

end Aiur.Generic.Derive
