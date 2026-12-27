import IxOS.Steward

/-!
# 100% Pure-Ix Steward, Confined Client & Rogue-Cap SIP Entrypoints (`IxStewardApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in any SIP!**):

1. `IxStewardMod.ixStewardStep` (`EntryKind.actor`, `ixStewardAddr`):
   Boot-privileged pure-Ix Steward service (`ch0 = chanRecv StewardReq`,
   `ch1 = chanSend StewardResp`) mediating Monitor telemetry, entry lookups, least-privilege
   scoped child launches (`spawnTypedCaps`), and permanent self-attenuation (`dropCaps`).
2. `IxStewardMod.ixStewardClientStep` (`EntryKind.actor`, `ixStewardClientAddr`):
   Pure-Ix client (`ch0 = chanSend StewardReq`, `ch1 = chanRecv StewardResp`) that permanently
   drops all of its own caps (`dropCaps 31` -> `caps = 0`) and verifies Steward delegation,
   policy enforcement, confined rogue rejection, and permanent capability revocation.
3. `IxStewardMod.ixRogueCapStep` (`EntryKind.actor`, `ixRogueCapAddr`):
   Adversarial confined leaf SIP (`capMask = 0`, `ch0 = chanSend natWordHash`) that attempts
   all 5 unauthorized control-plane operations and verifies every single one is blocked.
-/

set_option autoImplicit false

namespace IxStewardMod

open IxOS.Steward

/-- 100% pure-Ix Steward service SIP actor entrypoint. -/
def ixStewardStep (st : StewardState) (ev : StewardEvent) : StewardStep StewardState :=
  runStewardActor st ev

/-- 100% pure-Ix confined Steward demo client SIP actor entrypoint. -/
def ixStewardClientStep (st : ClientState) (ev : StewardClientEvent) :
    StewardClientStep ClientState :=
  runStewardClientActor st ev

/-- 100% pure-Ix adversarial confined rogue-cap SIP actor entrypoint. -/
def ixRogueCapStep (st : RogueState) (ev : RogueCapEvent) : RogueCapStep RogueState :=
  runRogueCapActor st ev

end IxStewardMod
