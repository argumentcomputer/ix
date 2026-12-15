namespace MtMandelbrot

def mandelIter (crU ciU : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k + 1, zrU, ziU =>
    let bias : Nat := 134217728 -- 8 * 2^24
    let zrNeg := zrU < bias
    let ziNeg := ziU < bias
    let zrAbs := if zrNeg then bias - zrU else zrU - bias
    let ziAbs := if ziNeg then bias - ziU else ziU - bias
    let zr2 := (zrAbs * zrAbs) >>> 24
    let zi2 := (ziAbs * ziAbs) >>> 24
    if zr2 + zi2 > 67108864 then 0 -- 4 * 2^24
    else
      let prod := (zrAbs * ziAbs) >>> 23
      let nziU := if zrNeg == ziNeg then ciU + prod else ciU - prod
      let nzrU := crU + zr2 - zi2
      mandelIter crU ciU k nzrU nziU

def runWorker (nThreads tid n : Nat) : Nat := Id.run do
  let s : Nat := 16777216      -- 2^24
  let bias : Nat := 134217728  -- 8 * 2^24
  let half3 : Nat := 25165824  -- 1.5 * 2^24
  let mut acc : Nat := 0
  let myRows := if n > tid then (n - 1 - tid) / nThreads + 1 else 0
  for k in [0:myRows] do
    let row := tid + k * nThreads
    let ciU := bias - s + (2 * row * s) / n
    let mut rowCount : Nat := 0
    for col in [0:n] do
      let crU := bias - half3 + (2 * col * s) / n
      rowCount := rowCount + mandelIter crU ciU 50 bias bias
    acc := acc + rowCount
  return acc

end MtMandelbrot

def worker (nThreads tid arg : Nat) : Nat :=
  MtMandelbrot.runWorker nThreads tid arg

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
