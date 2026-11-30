import Lean.Data.Json.Basic
import Lean.Data.Json.FromToJson

/-! # Flat JSON: a deeply nested value at a constant nesting depth

A certificate's text is refused before it is parsed when it nests deeper than
`Src.Hints.maxJsonDepth` (`Src.Hints.checkJsonText`), since the parser recurses on the
nesting. A plain-RC ownership certificate nests as deep as a function body is long (each
binding and each `inc`/`dec` is one level), so a long straight-line function's certificate is
past that limit whatever its size. Its *flat form* is the same value as a list of tokens, in
preorder:

* an array of `k` elements is the header token `[k]`, followed by the tokens of its elements;
* any other value (a string, a number, `null`, a Boolean, an object) is itself;

written `["ixcc/json-flat/1", [token, …]]`, which nests three levels whatever it holds.

`expand` reads a value back: the value of a flat form, any other value unchanged. It uses an
explicit stack (no recursion), so its cost is linear in the tokens, and it refuses a value
nested past the bound its caller gives, so what it returns is never deeper than the decoder
that reads it next accepts. `compact` writes the flat form only when the value nests deeper
than `flatAbove`, so a value within it keeps its nested text, byte for byte. Neither is
trusted for anything: the reader's result is decoded and checked like any other. -/

set_option autoImplicit false

namespace IxCC.Recheck.JsonFlat

open Lean (Json toJson)

/-- The flat form's tag. -/
def tag : String := "ixcc/json-flat/1"

/-- `compact` writes values nesting deeper than this flat. -/
def flatAbove : Nat := 256

/-- Whether `j` nests at most `n` array levels (a non-array is level `0`; objects are not
looked into). -/
def depthAtMost : Nat → Json → Bool
  | 0, .arr _ => false
  | n + 1, .arr xs => xs.all (depthAtMost n ·)
  | _, _ => true

/-- An array's header token: `[k]`. -/
def header (k : Nat) : Json := .arr #[toJson k]

/-- The flat tokens of `j` after `out`, in preorder; `none` past `fuel` levels. -/
def flattenAux : Nat → Json → Array Json → Option (Array Json)
  | 0, .arr _, _ => none
  | fuel + 1, .arr xs, out => xs.foldlM (fun out x => flattenAux fuel x out) (out.push (header xs.size))
  | _, v, out => some (out.push v)

/-- The flat tokens of `j` (`none` past `2^20` levels). -/
def flatten (j : Json) : Option (Array Json) := flattenAux (2 ^ 20) j #[]

/-- `j` as written: its flat form when it nests deeper than `flatAbove` (and fewer than `2^20`
levels), else `j`. -/
def compact (j : Json) : Json :=
  if depthAtMost flatAbove j then j
  else match flatten j with
    | some toks => .arr #[.str tag, .arr toks]
    | none => j

/-- The value of flat tokens, nested at most `maxDepth` arrays deep: the inverse of `flatten`
(`unflatten (flatten j) = j` for every `j` within the bound). Refuses tokens that are not one
value, a header that is not `[k]` with `k` a natural number, and a value nested past
`maxDepth`. -/
def unflatten (toks : Array Json) (maxDepth : Nat) : Except String Json := do
  -- the open arrays, innermost last: how many elements each has, and those read so far
  let mut stack : Array (Nat × Array Json) := #[]
  let mut root : Option Json := none
  for tok in toks do
    if root.isSome then throw "json-flat: tokens after the value"
    let mut done? : Option Json := none
    match tok with
    | .arr a =>
      let some n := a[0]? | throw "json-flat: an array token is not a header [k]"
      unless a.size == 1 do throw "json-flat: an array token is not a header [k]"
      let k ← n.getNat?
      if k == 0 then done? := some (.arr #[])
      else
        if stack.size ≥ maxDepth then throw s!"json-flat: a value nested deeper than {maxDepth}"
        stack := stack.push (k, #[])
    | v => done? := some v
    if let some v0 := done? then
      -- add the value to the innermost open array, closing every array it completes
      let mut v := v0
      let mut closing := true
      for _ in [:stack.size + 1] do
        if !closing then break
        match stack.back? with
        | none =>
          root := some v
          closing := false
        | some (k, acc) =>
          stack := stack.pop
          let acc := acc.push v
          if acc.size == k then v := .arr acc
          else
            stack := stack.push (k, acc)
            closing := false
  unless stack.isEmpty do throw "json-flat: an array is missing elements"
  match root with
  | some v => pure v
  | none => throw "json-flat: no value"

/-- `j` read back: the value of its flat form when it is one (`["ixcc/json-flat/1", [token,
…]]`, nested at most `maxDepth` deep), else `j` itself. -/
def expand (j : Json) (maxDepth : Nat) : Except String Json :=
  match j with
  | .arr a =>
    match a.toList with
    | [.str t, .arr toks] => if t == tag then unflatten toks maxDepth else .ok j
    | _ => .ok j
  | _ => .ok j

end IxCC.Recheck.JsonFlat
