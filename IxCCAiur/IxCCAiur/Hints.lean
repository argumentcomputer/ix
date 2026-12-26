import Aiur.Library.U32.Hints
import Aiur.Library.U64.Hints
import Aiur.Library.U32.Goldilocks
import Aiur.Modules.Link

/-! # Host advice for lowered programs

The lowered module reads host advice (`hint`) on:
* `bytes_le` (`Aiur.Library.U64.hints`),
* `u32.{bytes,sub,add,add3,lt}` (`Aiur.Library.U32.hints`),
* `ixcc.divmod` (quotient and remainder for 56-bit field division helpers),
* `ixcc.divmod64` (quotient and remainder for 64-bit word division helper `Lower.wDivmod`),
* `ixcc.guess.<fn>` (Tier-2 verified `guess` hints answered by evaluating the
  original pure-Lean function in the unmodified pre-guess advice program).

Advice is outside the program's meaning. In Formal Aiur's source semantics a
hint evaluates to any constant of its type (`Aiur.Generic.SourceSemantics`,
rule `hint`), and the lowered program checks what it is given: the division
helpers check `q * y + r = x` and `r < y` on range-checked words
(`Gadgets.divmod_sound`, `Gadgets.wDivmod_sound`). A wrong answer here loses
a derivation; it cannot make a wrong one.

`dispatcher` and `dispatcherWithAdvice` are the honest providers for the Lean
evaluator (`Aiur.Modules.Prepared.run`). The Rust host registers the same
channels (`crates/aiur/src/library/{u32,u64,ixcc}.rs`). -/

namespace IxCC.AiurBackend.Hints

/-- The number whose little-endian bytes are `bytes`: eight fields, each below `256`. -/
def wordOfBytes {F : Type} (toNat : F → Nat) (bytes : List (Aiur.Constant F)) : Option Nat :=
  if bytes.length != 8 then none else
    bytes.foldr (fun b acc => match b, acc with
      | .field x, some n => if toNat x < 256 then some (toNat x + 256 * n) else none
      | _, _ => none) (some 0)

/-- The honest advice for a lowered program over a field whose elements are
read as naturals by `toNat`: `(x / y, x % y)` on `ixcc.divmod` (Lean's
conventions at `y = 0`: quotient `0`, remainder `x`); on `ixcc.divmod64`, for
two 64-bit words given as their little-endian bytes, the quotient and the
remainder as 32-bit halves `(q % 2^32, q / 2^32, r % 2^32, r / 2^32)` (the same
conventions at `y = 0`); plus `UInt64` and `UInt32` library advice on every
other channel. -/
def dispatcher {F : Type} [NatCast F] (toNat : F → Nat) : Aiur.HintDispatcher F :=
  fun channel key =>
    match channel, key with
    | "ixcc.divmod", .tuple [.field x, .field y] =>
      .ok (.tuple [.field ((toNat x / toNat y : Nat) : F), .field ((toNat x % toNat y : Nat) : F)])
    | "ixcc.divmod", _ => .error (.message "invalid divmod key")
    | "ixcc.divmod64", .tuple [.tuple xs, .tuple ys] =>
      match wordOfBytes toNat xs, wordOfBytes toNat ys with
      | some x, some y =>
        let q := x / y
        let r := x % y
        .ok (.tuple [.field ((q % 4294967296 : Nat) : F), .field ((q / 4294967296 : Nat) : F),
          .field ((r % 4294967296 : Nat) : F), .field ((r / 4294967296 : Nat) : F)])
      | _, _ => .error (.message "invalid divmod64 key")
    | "ixcc.divmod64", _ => .error (.message "invalid divmod64 key")
    | _, _ =>
      Aiur.Library.U64.hints toNat
        (Aiur.Library.U32.hints toNat (fun _ _ => .error .unavailable)) channel key

/-- Extended honest host advice supporting Tier-2 `"ixcc.guess.<fn>"` channels by
executing the corresponding pure-Lean entrypoint (`Prog::<fn>_advice` if present,
otherwise `Prog::<fn>`) in the unmodified pre-guess `Aiur.Modules.Prepared` program. -/
def dispatcherWithAdvice {F : Type} [Field F] [DecidableEq F] (toNat : F → Nat)
    (advice : Option (Σ p : Aiur.Modules.Program F, Aiur.Modules.Prepared p))
    (fuel : Nat := 100000000) : Aiur.HintDispatcher F :=
  let base := dispatcher toNat
  fun channel key =>
    if channel.startsWith "ixcc.guess." then
      match advice with
      | none => .error (.message s!"no advice program provided for guess channel '{channel}'")
      | some ⟨_, prep⟩ =>
        let fnName := String.ofList (channel.toList.drop 11)
        let advEntry := "Prog::" ++ fnName ++ "_advice"
        let entryName := if (prep.find? advEntry).isSome then advEntry else "Prog::" ++ fnName
        match key with
        | .tuple args =>
          let adviceHints := prep.environment.source.checkedHints base
          match prep.run entryName (args.map Aiur.Constant.toValue) fuel adviceHints with
          | .ok (value, _) =>
            match value.toConstant? with
            | some c => .ok c
            | none => .error (.message s!"guess advice '{entryName}' returned pointer-bearing value")
          | .error e => .error (.message s!"guess advice '{entryName}' failed: {e}")
        | _ => .error (.message s!"invalid guess key for '{channel}': expected tuple")
    else
      base channel key

/-- Host-side witness stream store answering `"ixvm.io.{claim,info,tag,read}"` hints
in Formal Aiur's fuelled Lean evaluator, matching `crates/ixvm/src/{lib,io}.rs`. -/
structure IxvmHostStreams where
  /-- Claim digest (8 LE u32 words) → `(idx, len)` in channel `0`. -/
  claimIdxLen : List (List Nat × Nat × Nat) := []
  /-- `(channel, 32 address bytes)` → `(idx, len)` in `channel` (`1, 2, 4, 6, 7`). -/
  infoIdxLen : List (Nat × List Nat × Nat × Nat) := []
  /-- `(channel, 32 address bytes)` → `tag : Nat` (channel `3`). -/
  tags : List (Nat × List Nat × Nat) := []
  /-- `(channel, arenaBytes)` backing `"ixvm.io.read"` at `(channel, idx)`. -/
  arenas : List (Nat × ByteArray) := []
  deriving Inhabited

private def fieldListToNats {F : Type} (toNat : F → Nat) :
    List (Aiur.Constant F) → Option (List Nat)
  | [] => some []
  | .field x :: rest => (fieldListToNats toNat rest).map (toNat x :: ·)
  | _ => none

/-- Honest host advice extending `fallback` (default `dispatcher`) with the four
`IxVM` IO hint channels (`"ixvm.io.claim"`, `"ixvm.io.info"`, `"ixvm.io.tag"`,
`"ixvm.io.read"`). -/
def dispatcherWithIxvmIO {F : Type} [NatCast F] (toNat : F → Nat)
    (streams : IxvmHostStreams)
    (fallback : Aiur.HintDispatcher F := dispatcher toNat) : Aiur.HintDispatcher F :=
  fun channel key =>
    match channel, key with
    | "ixvm.io.claim", .tuple ds =>
      match fieldListToNats toNat ds with
      | some ws =>
        if ws.length == 8 then
          match streams.claimIdxLen.find? (·.1 == ws) with
          | some (_, idx, len) => .ok (.tuple [.field (idx : F), .field (len : F)])
          | none => .error (.message "missing ixvm.io.claim entry")
        else .error (.message "invalid ixvm.io.claim key length")
      | none => .error (.message "invalid ixvm.io.claim key")
    | "ixvm.io.info", .tuple [.field ch, .tuple keyBs] =>
      match fieldListToNats toNat keyBs with
      | some bs =>
        if bs.length == 32 then
          match streams.infoIdxLen.find? (fun e => e.1 == toNat ch && e.2.1 == bs) with
          | some (_, _, idx, len) => .ok (.tuple [.field (idx : F), .field (len : F)])
          | none => .error (.message "missing ixvm.io.info entry")
        else .error (.message "invalid ixvm.io.info key length")
      | none => .error (.message "invalid ixvm.io.info key")
    | "ixvm.io.tag", .tuple [.field ch, .tuple keyBs] =>
      match fieldListToNats toNat keyBs with
      | some bs =>
        if bs.length == 32 || bs.length == 64 then
          match streams.tags.find? (fun e => e.1 == toNat ch && e.2.1 == bs) with
          | some (_, _, tag) => .ok (.field (tag : F))
          | none => .error (.message "missing ixvm.io.tag entry")
        else .error (.message "invalid ixvm.io.tag key")
      | none => .error (.message "invalid ixvm.io.tag key")
    | "ixvm.io.read", .tuple [.field ch, .field idx] =>
      match streams.arenas.find? (·.1 == toNat ch) with
      | some (_, ba) =>
        let i := toNat idx
        if h : i < ba.size then
          .ok (.field ((ba[i]'h).toNat : F))
        else .error (.message "ixvm.io.read index out of bounds")
      | none => .error (.message "missing ixvm.io.read channel")
    | _, _ => fallback channel key

end IxCC.AiurBackend.Hints
