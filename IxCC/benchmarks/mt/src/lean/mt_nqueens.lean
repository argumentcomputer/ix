namespace MtNQueens

abbrev Solution := List Nat
abbrev Solutions := List (List Nat)

def safe (queen diag : Nat) : Solution → Bool
  | q :: qs => queen != q && queen != q + diag && queen + diag != q && safe queen (diag + 1) qs
  | [] => true

def appendSafe : Nat → Solution → Solutions → Solutions
  | 0, _, xss => xss
  | queen + 1, xs, xss =>
    if safe (queen + 1) 1 xs then appendSafe queen xs (((queen + 1) :: xs) :: xss)
    else appendSafe queen xs xss

def extend (queen : Nat) (acc : Solutions) : Solutions → Solutions
  | xs :: rest => extend queen (appendSafe queen xs acc) rest
  | [] => acc

def findFrom (n : Nat) : Nat → Solutions → Solutions
  | 0, solns => solns
  | steps + 1, solns => findFrom n steps (extend n [] solns)

def runWorker (nThreads tid n : Nat) : Nat := Id.run do
  if n ≤ 1 then
    return if tid == 0 then 1 else 0
  let mut acc : Nat := 0
  let mut taskIdx : Nat := 0
  for r0 in [1:n + 1] do
    for r1 in [1:n + 1] do
      if r1 != r0 && r1 != r0 + 1 && r1 + 1 != r0 then
        if taskIdx % nThreads == tid then
          let solns := findFrom n (n - 2) [[r1, r0]]
          acc := acc + solns.length
        taskIdx := taskIdx + 1
  return acc

end MtNQueens

def worker (nThreads tid arg : Nat) : Nat :=
  MtNQueens.runWorker nThreads tid arg

def main : List String → IO UInt32
  | [ts, ns] =>
    match ts.toNat?, ns.toNat? with
    | some nThreads, some arg => do
      if nThreads < 1 || nThreads > 256 then return 2
      let mut tasks : Array (Task Nat) := Array.emptyWithCapacity (nThreads - 1)
      for t in [1:nThreads] do
        tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ => worker nThreads t arg)
      let mut total := worker nThreads 0 arg
      for task in tasks do
        total := total + task.get
      IO.println total
      return 0
    | _, _ => return 1
  | _ => return 1
