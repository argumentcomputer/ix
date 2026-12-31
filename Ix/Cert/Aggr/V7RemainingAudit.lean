import Ix.Cert.Aggr.V7RangeInputs
import Ix.Cert.Aggr.V7LinkInputs

/-! Exercise the five controllers in both prepared programs. An observed
call is useful only in the same source world as the selected bodies and
the compound constant used by the two linking paths.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic
open _root_.MultiStark (F)

run_cmd do
  let names := Ranges.program.functions.map (·.name) ++
    RangeDynamic.program.functions.map (·.name) ++ Links.program.functions.map (·.name)
  unless names.length == 14 && names.eraseDups.length == 14 do
    throwError "missing or repeated range or link declaration"
  for (isFixed,p) in [(false,_root_.MultiStark.V7.aggregateV7CompactProgram),(true,fixedTemplate)] do
    let built ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let src := built.environment.source
    let agrees (s : Source F) := check s && checkFns s PairDispatch.program &&
      checkFns s Catalog.program && checkFns s Ranges.program && checkFns s Links.program &&
      linkOne s && checkFns s (if isFixed then RangeFixed.program else RangeDynamic.program)
    unless agrees src do throwError "production controller or constant mismatch"
    if checkFns src (if isFixed then RangeDynamic.program else RangeFixed.program) then
      throwError "the two range verification modes were confused"
    for name in names do
      let fs := src.program.functions.map fun f =>
        if f.name == name then { f with body := .tuple [] } else f
      if agrees { src with program := { src.program with functions := fs } } then
        throwError "accepted a changed range or linking body: {name}"
    let lacking := src.program.consts.filter (·.name != "UInt64::ONE")
    if linkOne { src with program := { src.program with consts := lacking } } then
      throwError "accepted a missing UInt64::ONE"
    for i in [:8] do
      let words := (List.range 8).map fun j =>
        Aiur.Generic.Pattern.literal (if j == i then 2 else if j == 0 then 1 else (0 : F))
      let altered := src.program.consts.map fun c =>
        if c.name == "UInt64::ONE" then { c with value := .array words } else c
      if linkOne { src with program := { src.program with consts := altered } } then
        throwError "accepted a changed byte {i} in UInt64::ONE"

end Ix.Cert.Aggr.V7Child
