namespace MtBinaryTrees

inductive Tree
  | nil
  | node (l r : Tree)
instance : Inhabited Tree := ⟨.nil⟩

def make' (n : UInt32) : Nat → Tree
  | 0 => .node .nil .nil
  | d + 1 => .node (make' n d) (make' (n + 1) d)

def make (d : UInt32) : Tree := make' d d.toNat

def check : Tree → Nat
  | .nil => 0
  | .node l r => 1 + check l + check r

def sumT (d : UInt32) : Nat → Nat → Nat
  | 0, t => t
  | i + 1, t =>
    let a := check (make d)
    sumT d i (t + a)

def minN : Nat := 4

def depthLoop (maxN nThreads tid : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, d, acc =>
    if d ≤ maxN then
      let iters := 2 ^ (maxN - d + minN)
      let lo := (iters * tid) / nThreads
      let hi := (iters * (tid + 1)) / nThreads
      let sub := sumT (UInt32.ofNat d) (hi - lo) 0
      depthLoop maxN nThreads tid fuel (d + 2) (acc + sub)
    else acc

def runWorker (nThreads tid arg : Nat) : Nat :=
  let maxN := Nat.max (minN + 2) arg
  let stretchN := maxN + 1
  let acc0 :=
    if tid == 0 then check (make (UInt32.ofNat stretchN))
    else 0
  let hasLong := (nThreads == 1 && tid == 0) || (nThreads > 1 && tid == 1)
  if hasLong then
    let longLived := make (UInt32.ofNat maxN)
    let acc1 := depthLoop maxN nThreads tid (maxN + 1) minN acc0
    acc1 + check longLived
  else
    depthLoop maxN nThreads tid (maxN + 1) minN acc0

end MtBinaryTrees

def worker (nThreads tid arg : Nat) : Nat :=
  MtBinaryTrees.runWorker nThreads tid arg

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
