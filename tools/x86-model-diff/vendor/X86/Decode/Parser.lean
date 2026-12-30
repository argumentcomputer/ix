-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Config.Choice

/-! A parser that asks for one byte at a time, so the machine decides how bytes are fetched. -/

@[expose] public section
namespace X86.Decode

inductive Parser (α : Type)
  | ret (a : α)
  /-- Not an instruction: the processor raises #UD. -/
  | invalid
  /-- Too many bytes: the processor raises #GP. -/
  | tooLong
  | unmodelled
  /-- Only processors that show `d` go on; others raise #UD. -/
  | mayReject (d : Choice) (rest : Parser α)
  /-- Under a manual's reading the processor raises #UD here, fetching no more. -/
  | reserved (d : Choice) (rest : Parser α)
  | next (k : Byte → Parser α)

def Parser.bind {α β : Type} : Parser α → (α → Parser β) → Parser β
  | .ret a, f => f a
  | .invalid, _ => .invalid
  | .tooLong, _ => .tooLong
  | .unmodelled, _ => .unmodelled
  | .mayReject d rest, f => .mayReject d (rest.bind f)
  | .reserved d rest, f => .reserved d (rest.bind f)
  | .next k, f => .next fun b => (k b).bind f

instance : Monad Parser where
  pure := .ret
  bind := Parser.bind

def Parser.byte : Parser Byte := .next .ret

def Parser.bytes : Nat → Parser (List Byte)
  | .zero => pure []
  | .succ n => do
    let b ← byte
    pure (b :: (← bytes n))

def Parser.unsigned (bits : Nat) : Parser (Bits 64) := do
  pure (Bits.ofBytes 64 (← bytes (bits / 8)))

def Parser.signed (bits : Nat) : Parser (Bits 64) := do
  pure (Bits.sext 64 (Bits.ofBytes bits (← bytes (bits / 8))))

def Parser.require (ok : Bool) : Parser Unit := if ok then pure () else .invalid

/-- Stop the parser when it asks for more than `left` bytes. -/
def Parser.upTo {α : Type} : Parser α → (left : Nat) → Parser α
  | .next _, .zero => .tooLong
  | .next k, .succ left => .next fun b => (k b).upTo left
  | .mayReject d rest, left => .mayReject d (rest.upTo left)
  | .reserved d rest, left => .reserved d (rest.upTo left)
  | p, _ => p

def Parser.accepting {α : Type} : Parser α → Parser α
  | .mayReject _ rest | .reserved _ rest => rest.accepting
  | p => p

/-- Feed both parsers the same bytes. If the first rejects them, the second is used under `d`. The
case that the second ends first is not modelled. While both run, the choices in the second are
dropped, which is exact only if the first has the same choices. -/
def Parser.orLenient {α : Type} (d : Choice) : Parser α → Parser α → Parser α
  | .invalid, .invalid => .invalid
  | .invalid, lenient => .mayReject d lenient
  | .mayReject other rest, lenient => .mayReject other (rest.orLenient d lenient)
  | .reserved other rest, lenient => .reserved other (rest.orLenient d lenient)
  | .next k, lenient =>
    match lenient.accepting with
    | .next j => .next fun b => (k b).orLenient d (j b)
    | .invalid => .next k
    | _ => .unmodelled
  | strict, _ => strict

/-- The result of a parser that takes exactly these bytes and meets no choice, or `none`. -/
def Parser.run {α : Type} : Parser α → List Byte → Option α
  | .ret a, [] => some a
  | .next k, b :: rest => (k b).run rest
  | _, _ => none

end X86.Decode
