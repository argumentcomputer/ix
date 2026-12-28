import IxOS.Agent

/-!
# 100% Pure-Ix Capability-Confined AI Coding Agent SIP Entrypoint (`IxAgentApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix-compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C, ZERO `NatLib`**):

- `IxAgentMod.ixAgentStep` (`EntryKind.actor`, `IxOS.Abi.ixAgentAddr`):
  Capability-confined autonomous coding agent SIP holding ONLY an explicit `DirCap`
  (`ch0 = fsReq`, `ch1 = fsResp`) and an explicit `NetCap` (`ch2 = netReq`, `ch3 = netResp`).
  Speaks RFC 8259 JSON (`IxOS.Json`), OpenAI `/v1/chat/completions` + RFC 9112 chunked
  HTTP/1.1 (`IxOS.AgentProto`), and surgical file inspection/editing (`IxOS.AgentEdit`).
-/

set_option autoImplicit false

namespace IxAgentMod

open IxOS.Agent

/-- 100% pure-Ix Capability-Confined AI Coding Agent SIP actor entrypoint. -/
def ixAgentStep (st : AgentState) (ev : AgentEvent) : AgentStep AgentState :=
  runAgentActor st ev

end IxAgentMod
