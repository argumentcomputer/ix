namespace MtPrimeCount

def primeGo (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d => if d * d > n then true else if n % d == 0 then false else primeGo n fuel (d + 1)

def isPrime (n : Nat) : Bool := n ≥ 2 && primeGo n n 2

def blockSize : Nat := 1024

def runWorker (nThreads tid n : Nat) : Nat := Id.run do
  let numBlocks := n / blockSize + 1
  if tid ≥ numBlocks then return 0
  let myBlocks := (numBlocks - 1 - tid) / nThreads + 1
  let mut acc : Nat := 0
  for k in [0:myBlocks] do
    let b := tid + k * nThreads
    let lo0 := b * blockSize
    let lo := if lo0 < 2 then 2 else lo0
    let hi0 := (b + 1) * blockSize - 1
    let hi := if hi0 > n then n else hi0
    if lo ≤ hi then
      for i in [lo:hi + 1] do
        if isPrime i then acc := acc + 1
  return acc

end MtPrimeCount

def worker (nThreads tid arg : Nat) : Nat :=
  MtPrimeCount.runWorker nThreads tid arg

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
