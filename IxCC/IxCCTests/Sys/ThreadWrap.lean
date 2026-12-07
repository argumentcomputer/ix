import IxCC.X86.Exe.Thread.Proof

/-!
# Certified Multi-Core ELF64 Wrapper CLI (`IxCCTests.Sys.ThreadWrap`)

Wraps any compiled IxCC `.o` exporting `cx_init` and `cx_<root>`
(`worker (nThreads tid : Nat) (arg1 ... argk : Nat) : Nat`, `2 ≤ arity ≤ 5`)
into a certified, zero-libc, seccomp-confined Linux x86-64 multi-core ELF64 executable
using `IxCC.X86.Exe.ThreadShell.writeChecked`.

Usage:
```
  --obj <worker.o>         Compiled IxCC ELF64 object (required)
  -o <out.elf>             Output standalone executable path (required)
  --root <name>            Export root name (default: worker; auto-prefixed with cx_ if needed)
  --arity <2..5>           Worker arity including (nThreads, tid) (default: 3)
  --reduce <sum|xor>       Reduction over per-thread results (default: sum)
  --max-threads <1..64>    Maximum runtime thread slots (default: 24)
  --stack-mb <n>           Per-thread stack size in MiB (default: 8)
  --stack <bytes>          Per-thread stack size in bytes (overrides --stack-mb)
  --region-mb <n>          Per-thread heap size in MiB (default: 512)
  --region <bytes>         Per-thread heap size in bytes (overrides --region-mb)
```
-/

set_option autoImplicit false

namespace IxCCTests.Sys.ThreadWrap

open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open System

structure CliOpts where
  objPath : Option FilePath := none
  outPath : Option FilePath := none
  rootName : String := "worker"
  arity : Nat := 3
  reduce : ReduceOp := .sum
  maxThreads : Nat := 24
  stackBytes : Nat := 8 * 2 ^ 20
  regionBytes : Nat := 512 * 2 ^ 20
  deriving Inhabited

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag}: expected non-negative integer, got {val}"

private def parseArgs (opts : CliOpts) : List String → Except String CliOpts
  | [] => .ok opts
  | "--obj" :: p :: rest => parseArgs { opts with objPath := some ⟨p⟩ } rest
  | "-o" :: p :: rest => parseArgs { opts with outPath := some ⟨p⟩ } rest
  | "--out" :: p :: rest => parseArgs { opts with outPath := some ⟨p⟩ } rest
  | "--root" :: r :: rest => parseArgs { opts with rootName := r } rest
  | "--arity" :: v :: rest => do
      let n ← parseNatArg "--arity" v
      parseArgs { opts with arity := n } rest
  | "--reduce" :: "sum" :: rest => parseArgs { opts with reduce := .sum } rest
  | "--reduce" :: "xor" :: rest => parseArgs { opts with reduce := .xor } rest
  | "--reduce" :: other :: _ => .error s!"--reduce: expected sum or xor, got {other}"
  | "--max-threads" :: v :: rest => do
      let n ← parseNatArg "--max-threads" v
      parseArgs { opts with maxThreads := n } rest
  | "--stack-mb" :: v :: rest => do
      let n ← parseNatArg "--stack-mb" v
      parseArgs { opts with stackBytes := n * 2 ^ 20 } rest
  | "--stack" :: v :: rest => do
      let n ← parseNatArg "--stack" v
      parseArgs { opts with stackBytes := n } rest
  | "--region-mb" :: v :: rest => do
      let n ← parseNatArg "--region-mb" v
      parseArgs { opts with regionBytes := n * 2 ^ 20 } rest
  | "--region" :: v :: rest => do
      let n ← parseNatArg "--region" v
      parseArgs { opts with regionBytes := n } rest
  | flag :: _ => .error s!"unknown or incomplete option: {flag}"

private def normalizeRoot (name : String) : String :=
  if name.startsWith "cx_" then name else "cx_" ++ name

def runWrap (args : List String) : IO UInt32 := do
  match parseArgs {} args with
  | .error msg =>
      IO.eprintln s!"thread-wrap: {msg}"
      return 2
  | .ok opts =>
      let some objPath := opts.objPath
        | IO.eprintln "thread-wrap: missing required --obj <worker.o>"
          return 2
      let some outPath := opts.outPath
        | IO.eprintln "thread-wrap: missing required -o <out.elf>"
          return 2
      let objBytes ← IO.FS.readBinFile objPath
      let rootSym := normalizeRoot opts.rootName
      let layout : ThreadLayout := {
        maxThreads := opts.maxThreads
        stack := opts.stackBytes
        region := opts.regionBytes
      }
      let input : ThreadInput := {
        object := objBytes
        root := rootSym
        arity := opts.arity
        reduce := opts.reduce
        layout
      }
      match ThreadShell.writeChecked input with
      | .error err =>
          IO.eprintln s!"thread-wrap: certification refused: {err.render}"
          return 1
      | .ok cert =>
          IO.FS.writeBinFile outPath cert.checked.bytes
          IO.setAccessRights outPath { user := { read := true, write := true, execution := true } }
          let redStr := match opts.reduce with | .sum => "sum" | .xor => "xor"
          IO.println s!"thread-wrap: certified {outPath} ({cert.checked.bytes.size} bytes, root={rootSym}, arity={opts.arity}, reduce={redStr}, maxThreads={opts.maxThreads}, stack={opts.stackBytes}, region={opts.regionBytes}, segments={layout.segments.length}, Shell.Valid=true)"
          return 0

end IxCCTests.Sys.ThreadWrap

def main (args : List String) : IO UInt32 :=
  IxCCTests.Sys.ThreadWrap.runWrap args
