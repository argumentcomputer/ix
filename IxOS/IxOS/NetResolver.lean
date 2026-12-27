import IxOS.Net
import IxOS.NetDns

/-!
# `IxOS.NetResolver` — Dual-Stack Quotas/Timeouts, Isolated DNS Resolver Protocol & Verified TTL Cache

Kernel-pure, universe-0 (`Type 0`, `Init`-only, `IxCC`-friendly) networking security and
resolution module for IxOS:

1. **Dual-Stack IPv4/IPv6 Capability Policy, Bandwidth Quotas & Idle Timeouts
   (`DualStackPolicy`, `DualNetOp`, `RateState`, `tryConsumeQuota`, `isSocketIdleExpired`)**:
   - Models 5 capability bits (`tcpConnect`, `tcpListen`, `udp`, `external`, `ipv6`),
     loopback-only IPv4 (`127.0.0.0/8`) and IPv6 (`::1`) confinement, explicit blocking of
     IPv4-mapped IPv6 addresses (`::ffff:0:0/96`, e.g. `::ffff:8.8.8.8`) when `allowExternal = false`,
     inclusive port ranges `[portMin, portMax]` (ephemeral `0` only on bind/listen), live socket
     quotas, sliding/resetting per-window byte & packet rate limits, and idle socket timeouts.
   - IPv6 addresses are represented as 4 × 32-bit big-endian `UInt64` lanes (`ip6a..ip6d`,
     strictly `< 2^32 < 2^63`, immediate-safe for direct `IxCC` compilation with `::1 = (0, 0, 0, 1)`).
   - Proves 5-bit mask roundtrip (`toMask_ofMask`), delegation preorder (`canMint_refl`,
     `canMint_trans`), operation & quota non-amplification (`canMint_non_amplification`,
     `canMint_quota_non_amplification`), IPv6 loopback/disable/IPv4-mapped confinement,
     rate-budget enforcement (`tryConsumeQuota_respects_budget`), and idle-expiry monotonicity
     (`isSocketIdleExpired_monotonic`).

2. **Isolated DNS Resolver SIP Native-`IxCC` Wire Protocol (`DnsResolveReq`, `DnsResolveResp`, `DnsCap`)**:
   - Zero nullary constructors so every request and response is a uniform `IxCC` heap cell at
     slab offset `640`, matching `ixos_net_abi.h`, with pinned 256-bit protocol digests
     `dnsResolveReqTypeHash` and `dnsResolveRespTypeHash`.
   - Explicit capability handle `DnsCap` with zero ambient authority and canonical request builders.

3. **Verified Bounded `PF_R` DNS TTL Cache (`DnsCachedVal`, `DnsCacheEntry`, `DnsCache`)**:
   - Bounded-size, TTL-checked IPv4 (`A`) and IPv6 (`AAAA`) response cache with active expiration
     and per-`(name, isV6)` replacement.
   - Proves freshness of every hit (`lookupAt_returns_fresh`), rejection of expired entries
     (`lookupAt_never_returns_expired`), immediate post-insert hit (`insertAt_hits_when_fresh`),
     post-TTL miss (`insertAt_misses_after_ttl`), strict capacity bound (`insertAt_size_bounded`),
     eviction soundness (`evictExpired_all_fresh`), and lookup invariance under eviction
     (`evictExpired_preserves_lookup`), plus fail-closed `IxOS.NetDns` wire-packet integration.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`; all theorems depend
exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetResolver

open IxOS
open IxOS.Net
open IxOS.NetDns

/-! ## 1. Dual-Stack IPv4/IPv6 Capability Policy, Bandwidth Quotas & Idle Timeouts -/

/-- Additional capability mask bit for IPv6 operations (`bit 4 = 16`). -/
def capIpv6 : UInt64 := 16

/-- Full 5-bit dual-stack capability mask (`connect | listen | udp | external | ipv6 = 31`). -/
def capMaskDualAll : UInt64 := 31

/-- Whether the 4 × 32-bit big-endian IPv6 lanes `(a, b, c, d)` denote IPv6 loopback `::1`
(`0:0:0:0:0:0:0:1`). -/
def isLoopbackIp6 (a b c d : UInt64) : Bool :=
  a == 0 && b == 0 && c == 0 && d == 1

/-- Whether the upper 96 bits `(a, b, c)` belong to the IPv4-mapped IPv6 prefix `::ffff:0:0/96`
(`0:0:0:0:0:ffff:x:y`). Used to block dual-stack loopback-bypass attacks such as `::ffff:8.8.8.8`. -/
def isIpv4MappedIp6 (a b c : UInt64) : Bool :=
  a == 0 && b == 0 && c == 0x0000FFFF

/-- Dual-stack IPv4/IPv6 capability policy governing protocol rights, external vs. loopback
addressing, port range, socket count, per-window bandwidth/packet quotas, and idle timeouts. -/
structure DualStackPolicy where
  allowTcpConnect     : Bool
  allowTcpListen      : Bool
  allowUdp            : Bool
  allowExternal       : Bool
  allowIpv6           : Bool
  portMin             : Nat
  portMax             : Nat
  maxSockets          : Nat
  maxBytesPerWindow   : Nat
  maxPacketsPerWindow : Nat
  idleTimeoutTicks    : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Decode a 5-bit capability mask (`bit 0=tcpConnect, 1=tcpListen, 2=udp, 3=external, 4=ipv6`)
together with port bounds, socket/rate quotas, and idle timeout into a `DualStackPolicy`. -/
def DualStackPolicy.ofMask (mask : Nat)
    (portMin portMax maxSockets maxBytes maxPkts idleTimeout : Nat) : DualStackPolicy :=
  { allowTcpConnect     := (mask % 2) == 1
    allowTcpListen      := ((mask / 2) % 2) == 1
    allowUdp            := ((mask / 4) % 2) == 1
    allowExternal       := ((mask / 8) % 2) == 1
    allowIpv6           := ((mask / 16) % 2) == 1
    portMin             := portMin
    portMax             := portMax
    maxSockets          := maxSockets
    maxBytesPerWindow   := maxBytes
    maxPacketsPerWindow := maxPkts
    idleTimeoutTicks    := idleTimeout }

/-- Encode a `DualStackPolicy`'s five boolean rights into the canonical 5-bit capability mask. -/
def DualStackPolicy.toMask (p : DualStackPolicy) : Nat :=
  (if p.allowTcpConnect then 1 else 0) +
  (if p.allowTcpListen  then 2 else 0) +
  (if p.allowUdp        then 4 else 0) +
  (if p.allowExternal   then 8 else 0) +
  (if p.allowIpv6       then 16 else 0)

/-- Dual-stack IPv4/IPv6 policy-checked network operations. -/
inductive DualNetOp where
  | tcp4Connect (ip4 : UInt32) (port : Nat)
  | tcp4Listen  (ip4 : UInt32) (port : Nat)
  | udp4Bind    (ip4 : UInt32) (port : Nat)
  | udp4SendTo  (ip4 : UInt32) (port : Nat)
  | tcp6Connect (a b c d : UInt64) (port : Nat)
  | tcp6Listen  (a b c d : UInt64) (port : Nat)
  | udp6Bind    (a b c d : UInt64) (port : Nat)
  | udp6SendTo  (a b c d : UInt64) (port : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- IPv4 address admission under `p`: if `p.allowExternal = false`, only `127.0.0.0/8` is allowed. -/
def DualStackPolicy.addr4Allowed (p : DualStackPolicy) (ip4 : UInt32) : Bool :=
  p.allowExternal || isLoopbackIp4 ip4

/-- IPv6 address admission under `p`: explicitly rejects IPv4-mapped IPv6 (`::ffff:0:0/96`)
whenever `p.allowExternal = false` (defending against `::ffff:8.8.8.8` dual-stack bypasses),
and permits only `p.allowExternal || isLoopbackIp6 a b c d`. -/
def DualStackPolicy.addr6Allowed (p : DualStackPolicy) (a b c d : UInt64) : Bool :=
  if !p.allowExternal && isIpv4MappedIp6 a b c then false
  else p.allowExternal || isLoopbackIp6 a b c d

/-- Port admission under `p`: inclusive `[portMin, portMax]`, with ephemeral port `0` permitted
only when `allowEphemeralZero = true` (local bind/listen). -/
def DualStackPolicy.portAllowed (p : DualStackPolicy) (port : Nat) (allowEphemeralZero : Bool) :
    Bool :=
  if allowEphemeralZero && port == 0 then true
  else decide (p.portMin ≤ port ∧ port ≤ p.portMax)

/-- Fail-closed admission decision for `op` under dual-stack policy `p` with `activeSockets`
currently open sockets. -/
def DualStackPolicy.permits (p : DualStackPolicy) (op : DualNetOp) (activeSockets : Nat) : Bool :=
  match op with
  | .tcp4Connect ip4 port =>
    p.allowTcpConnect &&
    p.addr4Allowed ip4 &&
    p.portAllowed port false &&
    decide (activeSockets < p.maxSockets)
  | .tcp4Listen ip4 port =>
    p.allowTcpListen &&
    p.addr4Allowed ip4 &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udp4Bind ip4 port =>
    p.allowUdp &&
    p.addr4Allowed ip4 &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udp4SendTo ip4 port =>
    p.allowUdp &&
    p.addr4Allowed ip4 &&
    p.portAllowed port false
  | .tcp6Connect a b c d port =>
    p.allowIpv6 &&
    p.allowTcpConnect &&
    p.addr6Allowed a b c d &&
    p.portAllowed port false &&
    decide (activeSockets < p.maxSockets)
  | .tcp6Listen a b c d port =>
    p.allowIpv6 &&
    p.allowTcpListen &&
    p.addr6Allowed a b c d &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udp6Bind a b c d port =>
    p.allowIpv6 &&
    p.allowUdp &&
    p.addr6Allowed a b c d &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udp6SendTo a b c d port =>
    p.allowIpv6 &&
    p.allowUdp &&
    p.addr6Allowed a b c d &&
    p.portAllowed port false

/-- Fail-closed capability delegation check: `parent` may mint `child` iff `child` never amplifies
any of the 5 boolean capability bits, never widens `[portMin, portMax]`, never raises `maxSockets`,
`maxBytesPerWindow`, or `maxPacketsPerWindow`, and never lengthens `idleTimeoutTicks`
(`child.idleTimeoutTicks ≤ parent.idleTimeoutTicks`). -/
def DualStackPolicy.canMint (parent child : DualStackPolicy) : Bool :=
  (!child.allowTcpConnect || parent.allowTcpConnect) &&
  (!child.allowTcpListen || parent.allowTcpListen) &&
  (!child.allowUdp || parent.allowUdp) &&
  (!child.allowExternal || parent.allowExternal) &&
  (!child.allowIpv6 || parent.allowIpv6) &&
  decide (parent.portMin ≤ child.portMin) &&
  decide (child.portMax ≤ parent.portMax) &&
  decide (child.maxSockets ≤ parent.maxSockets) &&
  decide (child.maxBytesPerWindow ≤ parent.maxBytesPerWindow) &&
  decide (child.maxPacketsPerWindow ≤ parent.maxPacketsPerWindow) &&
  decide (child.idleTimeoutTicks ≤ parent.idleTimeoutTicks)

/-! ### Rate-Limit Window & Idle Timeout State Machine (`RateState`) -/

/-- Per-capability fixed-window bandwidth and packet rate-limiting counters. -/
structure RateState where
  windowStartTick : Nat
  bytesUsed       : Nat
  packetsUsed     : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Attempt to charge one packet of `bytes` bytes against policy `p`'s rate limits at tick
`nowTick` with window duration `windowLen`.

If `windowLen > 0` and `st.windowStartTick + windowLen ≤ nowTick`, resets counters
(`bytesUsed := 0`, `packetsUsed := 0`, `windowStartTick := nowTick`). Returns `some` updated
`RateState` iff `bytesUsed' + bytes ≤ p.maxBytesPerWindow` and
`packetsUsed' + 1 ≤ p.maxPacketsPerWindow`, otherwise `none` (rate-limited). -/
def tryConsumeQuota (p : DualStackPolicy) (st : RateState) (nowTick windowLen bytes : Nat) :
    Option RateState :=
  let reset := decide (0 < windowLen ∧ st.windowStartTick + windowLen ≤ nowTick)
  let windowStart' := if reset then nowTick else st.windowStartTick
  let bytesUsed'   := if reset then 0 else st.bytesUsed
  let packetsUsed' := if reset then 0 else st.packetsUsed
  if bytesUsed' + bytes ≤ p.maxBytesPerWindow ∧ packetsUsed' + 1 ≤ p.maxPacketsPerWindow then
    some { windowStartTick := windowStart'
           bytesUsed       := bytesUsed' + bytes
           packetsUsed     := packetsUsed' + 1 }
  else
    none

/-- Whether a socket last active at `lastActiveTick` has exceeded policy `p`'s configured
idle timeout (`p.idleTimeoutTicks > 0`) by tick `nowTick`. -/
def isSocketIdleExpired (p : DualStackPolicy) (lastActiveTick nowTick : Nat) : Bool :=
  decide (0 < p.idleTimeoutTicks ∧ lastActiveTick + p.idleTimeoutTicks ≤ nowTick)

/-! ### Machine-Checked Theorems for Dual-Stack Policy, Quotas & Idle Timeouts -/

private theorem bool_imp_refl (b : Bool) : (!b || b) = true := by
  cases b <;> rfl

private theorem bool_imp_trans {a b c : Bool}
    (hab : (!b || a) = true) (hbc : (!c || b) = true) :
    (!c || a) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_imp_apply {parent child : Bool}
    (himp : (!child || parent) = true) (hc : child = true) :
    parent = true := by
  cases parent <;> cases child <;> simp_all

/-- 5-bit dual-stack capability mask roundtrip: decoding any `mask < 32` and re-encoding
recovers `mask` identically. -/
theorem DualStackPolicy.toMask_ofMask
    (mask portMin portMax maxSockets maxBytes maxPkts idleTimeout : Nat)
    (h : mask < 32) :
    (DualStackPolicy.ofMask mask portMin portMax maxSockets maxBytes maxPkts idleTimeout).toMask =
      mask := by
  unfold DualStackPolicy.toMask DualStackPolicy.ofMask
  dsimp only
  have h0 : (if (mask % 2 == 1) = true then 1 else 0) = mask % 2 := by
    have hb : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have h1 : (if ((mask / 2) % 2 == 1) = true then 2 else 0) = ((mask / 2) % 2) * 2 := by
    have hb : (mask / 2) % 2 = 0 ∨ (mask / 2) % 2 = 1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have h2 : (if ((mask / 4) % 2 == 1) = true then 4 else 0) = ((mask / 4) % 2) * 4 := by
    have hb : (mask / 4) % 2 = 0 ∨ (mask / 4) % 2 = 1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have h3 : (if ((mask / 8) % 2 == 1) = true then 8 else 0) = ((mask / 8) % 2) * 8 := by
    have hb : (mask / 8) % 2 = 0 ∨ (mask / 8) % 2 = 1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  have h4 : (if ((mask / 16) % 2 == 1) = true then 16 else 0) = ((mask / 16) % 2) * 16 := by
    have hb : (mask / 16) % 2 = 0 ∨ (mask / 16) % 2 = 1 := by omega
    rcases hb with hb | hb <;> simp [hb]
  rw [h0, h1, h2, h3, h4]
  omega

/-- Delegation reflexivity: every `DualStackPolicy` may mint an identical copy of itself. -/
theorem DualStackPolicy.canMint_refl (p : DualStackPolicy) : p.canMint p = true := by
  unfold DualStackPolicy.canMint
  simp only [bool_imp_refl, Nat.le_refl, decide_true, Bool.and_self]

/-- Delegation transitivity: chained dual-stack capability delegations remain monotonically
attenuated across all 5 capability bits, port bounds, socket/rate quotas, and idle timeouts. -/
theorem DualStackPolicy.canMint_trans {a b c : DualStackPolicy}
    (hab : a.canMint b = true) (hbc : b.canMint c = true) :
    a.canMint c = true := by
  unfold DualStackPolicy.canMint at hab hbc ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hac1, hal1⟩, hau1⟩, hae1⟩, ha61⟩, hpmin1⟩, hpmax1⟩, hsock1⟩, hbytes1⟩, hpkts1⟩, hto1⟩
  rcases hbc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hac2, hal2⟩, hau2⟩, hae2⟩, ha62⟩, hpmin2⟩, hpmax2⟩, hsock2⟩, hbytes2⟩, hpkts2⟩, hto2⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact bool_imp_trans hac1 hac2
  · exact bool_imp_trans hal1 hal2
  · exact bool_imp_trans hau1 hau2
  · exact bool_imp_trans hae1 hae2
  · exact bool_imp_trans ha61 ha62
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem DualStackPolicy.addr4Allowed_mono {parent child : DualStackPolicy} {ip4 : UInt32}
    (hext : (!child.allowExternal || parent.allowExternal) = true)
    (hallow : child.addr4Allowed ip4 = true) :
    parent.addr4Allowed ip4 = true := by
  unfold DualStackPolicy.addr4Allowed at hallow ⊢
  simp only [Bool.or_eq_true] at hallow ⊢
  rcases hallow with hc | hlo
  · exact Or.inl (bool_imp_apply hext hc)
  · exact Or.inr hlo

private theorem DualStackPolicy.addr6Allowed_mono {parent child : DualStackPolicy}
    {a b c d : UInt64}
    (hext : (!child.allowExternal || parent.allowExternal) = true)
    (hallow : child.addr6Allowed a b c d = true) :
    parent.addr6Allowed a b c d = true := by
  unfold DualStackPolicy.addr6Allowed at hallow ⊢
  cases hp : parent.allowExternal with
  | true => simp
  | false =>
    cases hc : child.allowExternal with
    | true => simp [hp, hc] at hext
    | false =>
      simp only [hc, Bool.not_false, Bool.true_and, Bool.false_or] at hallow
      simp only [Bool.not_false, Bool.true_and, Bool.false_or]
      exact hallow

private theorem DualStackPolicy.portAllowed_mono {parent child : DualStackPolicy}
    {port : Nat} {eph : Bool}
    (hpmin : parent.portMin ≤ child.portMin)
    (hpmax : child.portMax ≤ parent.portMax)
    (hallow : child.portAllowed port eph = true) :
    parent.portAllowed port eph = true := by
  unfold DualStackPolicy.portAllowed at hallow ⊢
  cases h0 : (eph && (port == 0)) with
  | true => rfl
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hallow ⊢
    omega

/-- **Dual-Stack Capability Non-Amplification Theorem:** any IPv4 or IPv6 operation permitted
by a minted child policy `child` (`parent.canMint child = true`) is already permitted by `parent`
at the same active socket count. -/
theorem DualStackPolicy.canMint_non_amplification
    {parent child : DualStackPolicy} {op : DualNetOp} {activeSockets : Nat}
    (hmint : parent.canMint child = true)
    (hperm : child.permits op activeSockets = true) :
    parent.permits op activeSockets = true := by
  unfold DualStackPolicy.canMint at hmint
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmint
  rcases hmint with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hac, hal⟩, hau⟩, hae⟩, ha6⟩, hpmin⟩, hpmax⟩, hsock⟩, _hbytes⟩, _hpkts⟩, _hto⟩
  cases op with
  | tcp4Connect ip4 port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hc, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨bool_imp_apply hac hc, addr4Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | tcp4Listen ip4 port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hl, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨bool_imp_apply hal hl, addr4Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | udp4Bind ip4 port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hu, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨bool_imp_apply hau hu, addr4Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | udp4SendTo ip4 port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true] at hperm ⊢
    rcases hperm with ⟨⟨hu, haddr⟩, hport⟩
    exact ⟨⟨bool_imp_apply hau hu, addr4Allowed_mono hae haddr⟩,
           portAllowed_mono hpmin hpmax hport⟩
  | tcp6Connect a b c d port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨⟨hv6, hc⟩, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨⟨bool_imp_apply ha6 hv6, bool_imp_apply hac hc⟩,
             addr6Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | tcp6Listen a b c d port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨⟨hv6, hl⟩, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨⟨bool_imp_apply ha6 hv6, bool_imp_apply hal hl⟩,
             addr6Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | udp6Bind a b c d port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨⟨hv6, hu⟩, haddr⟩, hport⟩, hact⟩
    exact ⟨⟨⟨⟨bool_imp_apply ha6 hv6, bool_imp_apply hau hu⟩,
             addr6Allowed_mono hae haddr⟩,
            portAllowed_mono hpmin hpmax hport⟩, by omega⟩
  | udp6SendTo a b c d port =>
    unfold DualStackPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true] at hperm ⊢
    rcases hperm with ⟨⟨⟨hv6, hu⟩, haddr⟩, hport⟩
    exact ⟨⟨⟨bool_imp_apply ha6 hv6, bool_imp_apply hau hu⟩,
            addr6Allowed_mono hae haddr⟩,
           portAllowed_mono hpmin hpmax hport⟩

/-- **Quota Non-Amplification Theorem:** if a minted child policy `child` admits a rate-limit
charge producing `st'`, then `parent` admits the exact same charge producing the identical
updated state `st'`. -/
theorem DualStackPolicy.canMint_quota_non_amplification
    {parent child : DualStackPolicy} {st st' : RateState} {nowTick windowLen bytes : Nat}
    (hmint : parent.canMint child = true)
    (hok : tryConsumeQuota child st nowTick windowLen bytes = some st') :
    tryConsumeQuota parent st nowTick windowLen bytes = some st' := by
  unfold DualStackPolicy.canMint at hmint
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmint
  rcases hmint with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hbytes⟩, hpkts⟩, _⟩
  unfold tryConsumeQuota at hok ⊢
  dsimp only at hok ⊢
  cases hres : decide (0 < windowLen ∧ st.windowStartTick + windowLen ≤ nowTick) <;>
  · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split at hok
    · split
      · exact hok
      · omega
    · cases hok

/-- **IPv6 Loopback Confinement (TCP connect):** without `allowExternal`, any non-`::1` IPv6
destination address is unconditionally denied. -/
theorem DualStackPolicy.ipv6Loopback_confines_connect
    (p : DualStackPolicy) (a b c d : UInt64) (port activeSockets : Nat)
    (hnoExt : p.allowExternal = false)
    (hnonLo : isLoopbackIp6 a b c d = false) :
    p.permits (.tcp6Connect a b c d port) activeSockets = false := by
  have haddr : p.addr6Allowed a b c d = false := by
    unfold DualStackPolicy.addr6Allowed
    cases isIpv4MappedIp6 a b c <;> simp [hnoExt, hnonLo]
  simp [DualStackPolicy.permits, haddr]

/-- **IPv6 Loopback Confinement (UDP sendTo):** without `allowExternal`, any non-`::1` IPv6
datagram target is unconditionally denied. -/
theorem DualStackPolicy.ipv6Loopback_confines_udpSend
    (p : DualStackPolicy) (a b c d : UInt64) (port activeSockets : Nat)
    (hnoExt : p.allowExternal = false)
    (hnonLo : isLoopbackIp6 a b c d = false) :
    p.permits (.udp6SendTo a b c d port) activeSockets = false := by
  have haddr : p.addr6Allowed a b c d = false := by
    unfold DualStackPolicy.addr6Allowed
    cases isIpv4MappedIp6 a b c <;> simp [hnoExt, hnonLo]
  simp [DualStackPolicy.permits, haddr]

/-- **IPv6 Kill-Switch:** when `p.allowIpv6 = false`, all four IPv6 operations fail closed. -/
theorem DualStackPolicy.ipv6Disabled_denies_all_v6
    (p : DualStackPolicy) (a b c d : UInt64) (port activeSockets : Nat)
    (hnoV6 : p.allowIpv6 = false) :
    p.permits (.tcp6Connect a b c d port) activeSockets = false ∧
    p.permits (.tcp6Listen a b c d port) activeSockets = false ∧
    p.permits (.udp6Bind a b c d port) activeSockets = false ∧
    p.permits (.udp6SendTo a b c d port) activeSockets = false := by
  simp [DualStackPolicy.permits, hnoV6]

/-- **IPv4-Mapped IPv6 Bypass Defense:** when `p.allowExternal = false`, every address in
`::ffff:0:0/96` (such as `::ffff:8.8.8.8`) is explicitly rejected by `addr6Allowed`. -/
theorem DualStackPolicy.ipv4Mapped_blocked_when_loopbackOnly
    (p : DualStackPolicy) (a b c d : UInt64)
    (hnoExt : p.allowExternal = false)
    (hmapped : isIpv4MappedIp6 a b c = true) :
    p.addr6Allowed a b c d = false := by
  simp [DualStackPolicy.addr6Allowed, hnoExt, hmapped]

/-- Concrete adversarial witness: a loopback-only IPv6-enabled policy denies TCP connect to
`::ffff:8.8.8.8` (`0, 0, 0x0000FFFF, 0x08080808`). -/
theorem DualStackPolicy.ipv4Mapped_8888_blocked_example :
    (DualStackPolicy.ofMask 23 1 65535 16 65536 100 300).permits
      (.tcp6Connect 0 0 0x0000FFFF 0x08080808 53) 0 = false := by
  decide

/-- Concrete honest positive witness: a loopback-only IPv6-enabled policy permits TCP connect
to `::1` (`0, 0, 0, 1`) on an in-range port under quota. -/
theorem DualStackPolicy.ipv6Loopback_connect_positive_example :
    (DualStackPolicy.ofMask 23 1 65535 16 65536 100 300).permits
      (.tcp6Connect 0 0 0 1 8080) 0 = true := by
  decide

/-- **Rate-Limit Budget Enforcement:** every successful `tryConsumeQuota` transition stays
within both `p.maxBytesPerWindow` and `p.maxPacketsPerWindow`. -/
theorem tryConsumeQuota_respects_budget
    (p : DualStackPolicy) (st st' : RateState) (nowTick windowLen bytes : Nat)
    (hok : tryConsumeQuota p st nowTick windowLen bytes = some st') :
    st'.bytesUsed ≤ p.maxBytesPerWindow ∧ st'.packetsUsed ≤ p.maxPacketsPerWindow := by
  unfold tryConsumeQuota at hok
  dsimp only at hok
  cases hres : decide (0 < windowLen ∧ st.windowStartTick + windowLen ≤ nowTick) <;>
  · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · rename_i hcond
      injection hok with hst
      subst hst
      exact hcond
    · cases hok

/-- **Idle-Expiry Monotonicity:** once a socket has expired at tick `t1`, it remains expired at
every later tick `t2 ≥ t1`. -/
theorem isSocketIdleExpired_monotonic
    (p : DualStackPolicy) (lastActiveTick t1 t2 : Nat)
    (hexp : isSocketIdleExpired p lastActiveTick t1 = true)
    (hle : t1 ≤ t2) :
    isSocketIdleExpired p lastActiveTick t2 = true := by
  unfold isSocketIdleExpired at hexp ⊢
  simp only [decide_eq_true_eq] at hexp ⊢
  omega

/-- **Idle-Timeout Attenuation (Positive Child Timeout):** if `parent` can mint `child` and
`child` keeps a non-zero timeout (`0 < child.idleTimeoutTicks`), any socket expired under
`parent` is also expired under `child`. -/
theorem DualStackPolicy.canMint_idleTimeout_non_amplification
    {parent child : DualStackPolicy} {lastActiveTick nowTick : Nat}
    (hmint : parent.canMint child = true)
    (hchildPos : 0 < child.idleTimeoutTicks)
    (hexp : isSocketIdleExpired parent lastActiveTick nowTick = true) :
    isSocketIdleExpired child lastActiveTick nowTick = true := by
  unfold DualStackPolicy.canMint at hmint
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmint
  unfold isSocketIdleExpired at hexp ⊢
  simp only [decide_eq_true_eq] at hexp ⊢
  omega

/-- **Zero-Authority Confinement:** a dual-stack policy with no protocol rights enabled denies
every IPv4 and IPv6 operation. -/
theorem DualStackPolicy.empty_denies_all (p : DualStackPolicy)
    (hc : p.allowTcpConnect = false) (hl : p.allowTcpListen = false) (hu : p.allowUdp = false)
    (op : DualNetOp) (activeSockets : Nat) :
    p.permits op activeSockets = false := by
  cases op <;> simp [DualStackPolicy.permits, hc, hl, hu]

/-- **Socket Quota Enforcement:** once `activeSockets ≥ p.maxSockets`, all six socket-creating
operations (IPv4 and IPv6 connect/listen/bind) are denied. -/
theorem DualStackPolicy.socketQuota_enforced
    (p : DualStackPolicy) (ip4 : UInt32) (a b c d : UInt64) (port activeSockets : Nat)
    (hfull : activeSockets ≥ p.maxSockets) :
    p.permits (.tcp4Connect ip4 port) activeSockets = false ∧
    p.permits (.tcp4Listen ip4 port) activeSockets = false ∧
    p.permits (.udp4Bind ip4 port) activeSockets = false ∧
    p.permits (.tcp6Connect a b c d port) activeSockets = false ∧
    p.permits (.tcp6Listen a b c d port) activeSockets = false ∧
    p.permits (.udp6Bind a b c d port) activeSockets = false := by
  have hnot : ¬ (activeSockets < p.maxSockets) := by omega
  simp [DualStackPolicy.permits, hnot]

/-! ## 2. Isolated DNS Resolver SIP Native-`IxCC` Wire Protocol (`DnsResolveReq` / `DnsResolveResp`) -/

/-- Canonical IxOS isolated DNS resolver request ADT (tags `0..4`; zero nullary constructors so
every request is a uniform `IxCC` heap cell at slab offset `640`, matching `ixos_net_abi.h`). -/
inductive DnsResolveReq where
  | resolveA    (name : String)          -- tag 0
  | resolveAaaa (name : String)          -- tag 1
  | stats       (dummy : UInt64)         -- tag 2
  | flush       (dummy : UInt64)         -- tag 3
  | quit        (code : UInt64)          -- tag 4
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Canonical IxOS isolated DNS resolver response ADT (tags `0..4`; zero nullary constructors so
every response is a uniform `PF_R` `IxCC` heap cell at slab offset `640`, matching `ixos_net_abi.h`).
IPv6 addresses are passed as 4 × 32-bit big-endian immediate-safe `UInt64` lanes `ip6a..ip6d`. -/
inductive DnsResolveResp where
  | okA     (ip4 ttl fromCache : UInt64)                             -- tag 0
  | okAaaa  (ip6a ip6b ip6c ip6d ttl fromCache : UInt64)             -- tag 1
  | okStats (hits misses entries rejectedLoops : UInt64)             -- tag 2
  | okUnit  (code : UInt64)                                          -- tag 3
  | err     (errno : UInt64)                                         -- tag 4
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Real α-invariant 256-bit Ixon v5 digest of `IxOS.NetResolver.DnsResolveReq`
(`38ba00a191973e73890f4ba462669089db9b1b0548763d18152d2a138f9719b5`;
matches `IXOS_DNS_RESOLVE_REQ_TYPE` in `ixos_net_abi.h`). -/
def dnsResolveReqTypeHash : Digest :=
  { w0 := 0x38ba00a191973e73
    w1 := 0x890f4ba462669089
    w2 := 0xdb9b1b0548763d18
    w3 := 0x152d2a138f9719b5 }

/-- Real α-invariant 256-bit Ixon v5 digest of `IxOS.NetResolver.DnsResolveResp`
(`4aff945a2e910fd9e34f2af3390a44998c3dbb2eb0bcfb00d57846e40ef61e94`;
matches `IXOS_DNS_RESOLVE_RESP_TYPE` in `ixos_net_abi.h`). -/
def dnsResolveRespTypeHash : Digest :=
  { w0 := 0x4aff945a2e910fd9
    w1 := 0xe34f2af3390a4499
    w2 := 0x8c3dbb2eb0bcfb00
    w3 := 0xd57846e40ef61e94 }

/-- Explicit capability handle naming an actor's Monitor-bound `(reqChan, respChan)` channel pair
to the isolated DNS resolver SIP. Grants zero ambient network or resolver authority. -/
structure DnsCap where
  reqChan  : UInt64
  respChan : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace DnsCap

/-- Standard primary `DnsCap` bound on actor channels `(0, 1)`. -/
def root : DnsCap := { reqChan := 0, respChan := 1 }

/-- Request IPv4 (`A`) resolution for domain `name`. -/
def resolveAReq (name : String) : DnsResolveReq :=
  DnsResolveReq.resolveA name

/-- Request IPv6 (`AAAA`) resolution for domain `name`. -/
def resolveAaaaReq (name : String) : DnsResolveReq :=
  DnsResolveReq.resolveAaaa name

/-- Query cache hit/miss/entry and rejected compression-loop counters. -/
def statsReq : DnsResolveReq :=
  DnsResolveReq.stats 0

/-- Flush all entries from the isolated resolver's `PF_R` TTL cache. -/
def flushReq : DnsResolveReq :=
  DnsResolveReq.flush 0

/-- Cleanly shut down the isolated DNS resolver SIP (root capability only). -/
def quitReq (code : UInt64 := 0) : DnsResolveReq :=
  DnsResolveReq.quit code

end DnsCap

/-! ## 3. Verified Bounded `PF_R` DNS TTL Cache (`DnsCacheEntry`, `DnsCache`) -/

/-- Cached IPv4 or IPv6 DNS answer payload. -/
inductive DnsCachedVal where
  | ipv4 (ip4 : UInt32)
  | ipv6 (a b c d : UInt64)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A single timestamped DNS cache record carrying its query key `(name, isV6)`, cached
address payload `val`, insertion tick `insertedAt`, and RFC 1035 TTL `ttl`. -/
structure DnsCacheEntry where
  name       : String
  isV6       : Bool
  val        : DnsCachedVal
  insertedAt : Nat
  ttl        : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether cache entry `e` is still strictly within its TTL window at tick `now`
(`now < e.insertedAt + e.ttl`). -/
def DnsCacheEntry.isFreshAt (e : DnsCacheEntry) (now : Nat) : Bool :=
  decide (now < e.insertedAt + e.ttl)

/-- Bounded immutable `PF_R` DNS TTL cache. -/
structure DnsCache where
  maxEntries : Nat
  entries    : List DnsCacheEntry
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Construct an empty `DnsCache` with capacity `maxEntries`. -/
def DnsCache.empty (maxEntries : Nat) : DnsCache :=
  { maxEntries := maxEntries, entries := [] }

/-- Clear all entries from `c`, preserving its configured capacity `maxEntries`. -/
def DnsCache.flush (c : DnsCache) : DnsCache :=
  { c with entries := [] }

/-- Look up the first matching fresh cache entry for `(name, isV6)` at tick `now`. -/
def DnsCache.lookupAt (c : DnsCache) (now : Nat) (name : String) (isV6 : Bool) :
    Option DnsCacheEntry :=
  c.entries.find? fun e => e.name == name && e.isV6 == isV6 && e.isFreshAt now

/-- Remove all expired entries (relative to tick `now`) from the cache. -/
def DnsCache.evictExpired (c : DnsCache) (now : Nat) : DnsCache :=
  { c with entries := c.entries.filter fun e => e.isFreshAt now }

/-- Insert `entry` into `c` at tick `now`:
1. Evicts all expired entries and any pre-existing entry with the same `(entry.name, entry.isV6)`;
2. If `c.maxEntries == 0`, yields an empty cache;
3. Otherwise prepends `entry` iff `entry.isFreshAt now = true`, and trims to `c.maxEntries` via
   `List.take c.maxEntries`. -/
def DnsCache.insertAt (c : DnsCache) (now : Nat) (entry : DnsCacheEntry) : DnsCache :=
  let kept := c.entries.filter fun e =>
    e.isFreshAt now && !(e.name == entry.name && e.isV6 == entry.isV6)
  if c.maxEntries == 0 then
    { c with entries := [] }
  else
    let updated := if entry.isFreshAt now then entry :: kept else kept
    { c with entries := updated.take c.maxEntries }

/-! ### Machine-Checked Theorems for the Bounded `PF_R` DNS TTL Cache -/

private theorem list_find?_eq_some {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) :
    x ∈ xs ∧ p x = true := by
  induction xs with
  | nil =>
    cases h
  | cons y ys ih =>
    simp only [List.find?] at h
    cases hy : p y with
    | true =>
      rw [hy] at h
      injection h with hxy
      subst hxy
      exact ⟨List.Mem.head _, hy⟩
    | false =>
      rw [hy] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hp⟩

private theorem list_find?_filter_of_imp {α : Type} {f g : α → Bool}
    (himp : ∀ x, g x = true → f x = true) (xs : List α) :
    (xs.filter f).find? g = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.filter, List.find?]
    cases hf : f y with
    | false =>
      have hg : g y = false := by
        cases hgy : g y with
        | false => rfl
        | true =>
          have hft := himp y hgy
          rw [hf] at hft
          cases hft
      simp only [hg, ih]
    | true =>
      simp only [List.find?]
      cases hg : g y with
      | true => rfl
      | false => exact ih

private theorem list_mem_of_mem_take {α : Type} {n : Nat} {xs : List α} {x : α}
    (h : x ∈ xs.take n) :
    x ∈ xs := by
  induction n generalizing xs with
  | zero =>
    cases h
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons y ys =>
      simp only [List.take] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

private theorem list_mem_filter {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.filter p) :
    x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.filter] at h
    cases hy : p y with
    | false =>
      rw [hy] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hp⟩
    | true =>
      rw [hy] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hy⟩
      | tail _ hmem =>
        obtain ⟨hm, hp⟩ := ih hmem
        exact ⟨List.Mem.tail _ hm, hp⟩

/-- **Cache Hit Soundness:** every entry returned by `lookupAt` matches `(name, isV6)` and is
strictly fresh (`now < e.insertedAt + e.ttl`). -/
theorem DnsCache.lookupAt_returns_fresh
    (c : DnsCache) (now : Nat) (name : String) (isV6 : Bool) (e : DnsCacheEntry)
    (h : c.lookupAt now name isV6 = some e) :
    e.name = name ∧ e.isV6 = isV6 ∧ now < e.insertedAt + e.ttl := by
  unfold DnsCache.lookupAt at h
  obtain ⟨_, hpred⟩ := list_find?_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq, DnsCacheEntry.isFreshAt, decide_eq_true_eq] at hpred
  exact ⟨hpred.1.1, hpred.1.2, hpred.2⟩

/-- **No Stale Hits:** if every matching entry for `(name, isV6)` in `c` has expired by `now`,
`c.lookupAt now name isV6` returns `none`. -/
theorem DnsCache.lookupAt_never_returns_expired
    (c : DnsCache) (now : Nat) (name : String) (isV6 : Bool)
    (hexp : ∀ e ∈ c.entries, e.name = name → e.isV6 = isV6 → e.insertedAt + e.ttl ≤ now) :
    c.lookupAt now name isV6 = none := by
  cases h : c.lookupAt now name isV6 with
  | none => rfl
  | some e =>
    have hmem : e ∈ c.entries := (list_find?_eq_some h).1
    obtain ⟨hname, hv6, hfresh⟩ := DnsCache.lookupAt_returns_fresh c now name isV6 e h
    have hle := hexp e hmem hname hv6
    omega

/-- **Fresh Insert Hits Immediately:** inserting a fresh entry into a non-zero-capacity cache
causes an immediate lookup at `now` for `(entry.name, entry.isV6)` to return `some entry`. -/
theorem DnsCache.insertAt_hits_when_fresh
    (c : DnsCache) (now : Nat) (entry : DnsCacheEntry)
    (hcap : 0 < c.maxEntries)
    (hfresh : now < entry.insertedAt + entry.ttl) :
    (c.insertAt now entry).lookupAt now entry.name entry.isV6 = some entry := by
  obtain ⟨m, hm⟩ : ∃ m, c.maxEntries = m + 1 := ⟨c.maxEntries - 1, by omega⟩
  have hfreshBool : entry.isFreshAt now = true := by
    simp [DnsCacheEntry.isFreshAt, hfresh]
  unfold DnsCache.insertAt DnsCache.lookupAt
  dsimp only
  rw [hm]
  simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, hfreshBool, List.take, List.find?,
    beq_self_eq_true, Bool.and_self]

/-- **TTL Expiration After Insert:** for any tick `tLater ≥ entry.insertedAt + entry.ttl`,
looking up `(entry.name, entry.isV6)` in `c.insertAt now entry` returns `none` (stale
pre-existing entries for the same key were evicted upon insertion). -/
theorem DnsCache.insertAt_misses_after_ttl
    (c : DnsCache) (now tLater : Nat) (entry : DnsCacheEntry)
    (hexp : entry.insertedAt + entry.ttl ≤ tLater) :
    (c.insertAt now entry).lookupAt tLater entry.name entry.isV6 = none := by
  apply DnsCache.lookupAt_never_returns_expired
  intro e hmem hname hv6
  unfold DnsCache.insertAt at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  · have hmemUpdated := list_mem_of_mem_take hmem
    split at hmemUpdated
    · cases hmemUpdated with
      | head => exact hexp
      | tail _ hmemKept =>
        have hp := (list_mem_filter hmemKept).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne] at hp
        rcases hp.2 with hneName | hneV6
        · exact absurd hname hneName
        · exact absurd hv6 hneV6
    · have hp := (list_mem_filter hmemUpdated).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne] at hp
      rcases hp.2 with hneName | hneV6
      · exact absurd hname hneName
      · exact absurd hv6 hneV6

/-- **Strict Capacity Bound:** `insertAt` never exceeds `c.maxEntries`. -/
theorem DnsCache.insertAt_size_bounded
    (c : DnsCache) (now : Nat) (entry : DnsCacheEntry) :
    (c.insertAt now entry).entries.length ≤ c.maxEntries := by
  unfold DnsCache.insertAt
  dsimp only
  split
  · simp
  · rw [List.length_take]
    exact Nat.min_le_left _ _

/-- **Eviction Freshness Invariant:** every entry remaining after `evictExpired now` is strictly
fresh at `now`. -/
theorem DnsCache.evictExpired_all_fresh
    (c : DnsCache) (now : Nat) :
    ∀ e ∈ (c.evictExpired now).entries, now < e.insertedAt + e.ttl := by
  intro e hmem
  unfold DnsCache.evictExpired at hmem
  have hp := (list_mem_filter hmem).2
  simp only [DnsCacheEntry.isFreshAt, decide_eq_true_eq] at hp
  exact hp

/-- **Eviction Lookup Invariance:** evicting expired entries at tick `now` never changes the
result of `lookupAt now` for any query key `(name, isV6)`. -/
theorem DnsCache.evictExpired_preserves_lookup
    (c : DnsCache) (now : Nat) (name : String) (isV6 : Bool) :
    (c.evictExpired now).lookupAt now name isV6 = c.lookupAt now name isV6 := by
  unfold DnsCache.evictExpired DnsCache.lookupAt
  dsimp only
  apply list_find?_filter_of_imp
  intro e hpred
  simp only [Bool.and_eq_true] at hpred
  exact hpred.2

/-- Every entry remaining in the cache after `insertAt now entry` is strictly fresh at `now`. -/
theorem DnsCache.insertAt_all_fresh
    (c : DnsCache) (now : Nat) (entry : DnsCacheEntry) :
    ∀ e ∈ (c.insertAt now entry).entries, now < e.insertedAt + e.ttl := by
  intro e hmem
  unfold DnsCache.insertAt at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  · have hmemUpdated := list_mem_of_mem_take hmem
    split at hmemUpdated
    · rename_i hfresh
      cases hmemUpdated with
      | head =>
        simp only [DnsCacheEntry.isFreshAt, decide_eq_true_eq] at hfresh
        exact hfresh
      | tail _ hmemKept =>
        have hp := (list_mem_filter hmemKept).2
        simp only [Bool.and_eq_true, DnsCacheEntry.isFreshAt, decide_eq_true_eq] at hp
        exact hp.1
    · have hp := (list_mem_filter hmemUpdated).2
      simp only [Bool.and_eq_true, DnsCacheEntry.isFreshAt, decide_eq_true_eq] at hp
      exact hp.1

/-- Flushing a cache clears all subsequent lookups. -/
theorem DnsCache.flush_clears_lookup
    (c : DnsCache) (now : Nat) (name : String) (isV6 : Bool) :
    c.flush.lookupAt now name isV6 = none := rfl

/-! ### Fail-Closed Integration with `IxOS.NetDns` Wire Decoder -/

/-- Extract the first IPv4 `A` answer record `(ip4, ttl)` from a decoded RFC 1035 `DnsMessage`.
Uses a wildcard fallback on `DnsRData` so extensions to `DnsRData` remain source-compatible. -/
def extractFirstARecord (msg : DnsMessage) : Option (UInt32 × Nat) :=
  msg.answers.findSome? fun rr =>
    match rr.rdata with
    | .a addr => some (addr.toUInt32, rr.ttl.toNat)
    | _       => none

/-- Decode an untrusted RFC 1035 wire DNS response using `IxOS.NetDns.decodeDnsMessage`, extract
the first `A` record, and insert it into `cache` at tick `now`. Fails closed (`none`) on any
malformed packet, compression loop, bad `RDLENGTH`, or missing `A` record. -/
def decodeAndCacheA (cache : DnsCache) (now : Nat) (name : String) (wirePacket : List UInt8) :
    Option (UInt32 × Nat × DnsCache) :=
  match decodeDnsMessage wirePacket with
  | none => none
  | some msg =>
    match extractFirstARecord msg with
    | none => none
    | some (ip4, ttl) =>
      let entry : DnsCacheEntry :=
        { name       := name
          isV6       := false
          val        := .ipv4 ip4
          insertedAt := now
          ttl        := ttl }
      some (ip4, ttl, cache.insertAt now entry)

/-- `decodeAndCacheA` preserves the cache capacity bound on every accepted wire packet. -/
theorem decodeAndCacheA_size_bounded
    (cache cache' : DnsCache) (now : Nat) (name : String) (wirePacket : List UInt8)
    (ip4 : UInt32) (ttl : Nat)
    (h : decodeAndCacheA cache now name wirePacket = some (ip4, ttl, cache')) :
    cache'.entries.length ≤ cache.maxEntries := by
  unfold decodeAndCacheA at h
  cases hdec : decodeDnsMessage wirePacket with
  | none => rw [hdec] at h; cases h
  | some msg =>
    rw [hdec] at h
    dsimp only at h
    cases hext : extractFirstARecord msg with
    | none => rw [hext] at h; cases h
    | some res =>
      rw [hext] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      exact DnsCache.insertAt_size_bounded cache now _

/-- Fail-closed adversarial witness: a wire packet containing an RFC 1035 compression self-loop
is rejected before touching the cache. -/
theorem decodeAndCacheA_rejects_compression_loop
    (cache : DnsCache) (now : Nat) (name : String) :
    decodeAndCacheA cache now name
      [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01] = none := by
  unfold decodeAndCacheA
  rw [decodeDnsMessage_rejects_compression_loop]

end IxOS.NetResolver
