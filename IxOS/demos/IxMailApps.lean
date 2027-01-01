import IxOS.Mail
import IxOS.MailClient

/-!
# 100% Pure-Ix Capability Mail Broker & Demo Client SIP Entrypoints (`IxMailApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in any SIP!**):

1. `IxMailMod.ixMailServerStep` (`EntryKind.actor`):
   Pure-Ix Capability Mail broker & lending policy engine (`ch0 = chanRecv MailReq`,
   `ch1 = chanSend MailResp`) executing `IxOS.Mail.runMailSipActor`.
2. `IxMailMod.ixMailClientStep` (`EntryKind.actor`):
   Pure-Ix zero-ambient-authority Capability Mail demo client (`ch0 = chanSend MailReq`,
   `ch1 = chanRecv MailResp`) executing `IxOS.MailClient.runMailDemoClientActor`.
-/

set_option autoImplicit false

namespace IxMailMod

open IxOS.Mail
open IxOS.MailClient

/-- 100% pure-Ix Capability Mail broker SIP actor entrypoint. -/
def ixMailServerStep (st : MailSipState) (ev : MailEvent) : MailStep MailSipState :=
  runMailSipActor st ev

/-- 100% pure-Ix zero-ambient-authority Capability Mail demo client SIP actor entrypoint. -/
def ixMailClientStep (st : MailClientState) (ev : MailClientEvent) :
    MailClientStep MailClientState :=
  runMailDemoClientActor st ev

end IxMailMod
