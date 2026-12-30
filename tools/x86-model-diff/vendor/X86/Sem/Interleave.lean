-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Prog

/-! Orders and interleavings of requests. -/

@[expose] public section
namespace X86

namespace Prog
variable {α β γ : Type}

/-- Whether to reorder `xs`, asked only if it has two elements or more. -/
def reorders (d : Choice) (xs : List α) : Prog Bool :=
  if xs.length ≤ᵇ 1 then pure false else shows d

/-- Any order in which an element moves ahead of an earlier one only if it `passes` it. -/
def reorder (passes : (later earlier : α) → Bool) : List α → Prog (List α)
  | [] => pure []
  | a :: rest => do
    let later ← reorder passes rest
    let i ← anyUpTo (later.takeWhile (passes · a)).length
    pure (later.take i ++ a :: later.drop i)

def permute (xs : List α) : Prog (List α) := reorder (fun _ _ => true) xs

/-- Any permutation under `d`, otherwise the list itself. -/
def shuffle (d : Choice) (xs : List α) : Prog (List α) := do
  if ← reorders d xs then permute xs else pure xs

/-- Issue any number of the given tree's requests, then hand the rest to `resume`. An exit may
instead end the result at once. -/
def overtake (resume : Prog β → Prog γ) : Prog β → Prog γ
  | .ask q k => do
    match ← anyBool with
    | false => resume (.ask q k)
    | true => .ask q fun a => overtake resume (k a)
  | .ret b => resume (.ret b)
  | .exit x => do if ← anyBool then .exit x else resume (.exit x)

/-- Every interleaving of two trees' requests. -/
def interleave : Prog α → Prog β → Prog (α × β)
  | .ask q k, u => overtake (fun rest => .ask q fun a => interleave (k a) rest) u
  | .ret a, u => do return (a, ← u)
  | .exit x, u => overtake (fun _ => .exit x) u

def interleaveAll : List (Prog α) → Prog (List α)
  | [] => pure []
  | t :: rest => do
    let x ← interleave t (interleaveAll rest)
    pure (x.1 :: x.2)

/-- Any interleaving under `d`, otherwise in sequence. -/
def parAll (d : Choice) (ts : List (Prog α)) : Prog (List α) := do
  if ← reorders d ts then interleaveAll ts else mapM (fun t => t) ts

def par (d : Choice) (t : Prog α) (u : Prog β) : Prog (α × β) := do
  if ← shows d then interleave t u else do pure (← t, ← u)

end Prog

end X86
