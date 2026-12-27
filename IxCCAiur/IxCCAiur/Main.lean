import IxCCAiur.Cli

/-! # `ixcc-aiur` CLI Entrypoint

Thin executable wrapper delegating to `IxCC.AiurBackend.Main` (defined in
`IxCCAiur.Cli` so library tests can import CLI parsing and policy checks
without colliding on `_root_.main`). -/

def main (argv : List String) : IO UInt32 := do
  match IxCC.AiurBackend.Main.parse argv {} with
  | .ok o => IxCC.AiurBackend.Main.run o
  | .error e =>
    IO.eprintln s!"ixcc-aiur: {e}"
    IO.eprintln IxCC.AiurBackend.Main.usage
    return 2
