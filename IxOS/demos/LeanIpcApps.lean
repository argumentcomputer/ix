/-!
# Pure-Lean Zero-Copy IPC & Process-Spawning SIPs (`LeanIpcApps.lean`)

Compiled **100% from Lean to native x86-64 `.ixsip`** with ZERO C compiler:
  `LeanIpcApps.lean`
    ──► `ix compile` (Lean → content-addressed Ixon v5 `.ixe`)
    ──► `ixcc compile` (Ixon → certified native x86-64 ELF64 `.o`, grounded)
    ──► `ixos-compile pack` (`.o` → validated `.ixsip`)
    ──► `ixosd` (loaded and executed live across 4 CPU cores!)

Exercises `IxOS.RtM.StepReq` kinds `0..7` (`write`, `yield`, `exit`, `bufPut`, `rtOp`):
- `LeanIpcApps.producerStep`: builds a message in a 64 KiB slab, prints its exact 64-bit
  virtual address, freezes it (`PF_R`), sends it zero-copy (`IXOS_MSG_FROZEN`) over `Chan a_T`,
  yields cooperatively, then builds and transfers a unique (`!`) slab (`IXOS_MSG_OWNED`).
- `LeanIpcApps.consumerStep`: blocks in `recv` on another CPU core, prints the **identical**
  64-bit virtual address and zero-copy payload bytes for both `FROZEN` and `OWNED` messages,
  and drops/frees both cleanly (0 leaked slabs).
- `LeanIpcApps.launcherStep`: uses `lookupBuf` (`ixos_lookup_entry`) and `spawnBuf`
  (`ixos_spawn`) from pure Lean to verify and dynamically spawn `LeanStepApps.fibStep(30)`
  and `LeanStepApps.echoStep("spawned by grounded lean")` across sibling CPU cores.
-/

namespace LeanIpcApps

private def pack (nextState req : UInt64) : UInt64 :=
  (nextState <<< (11 : UInt64)) ||| (req &&& (2047 : UInt64))

private def reqWrite1 (b : UInt64) : UInt64 :=
  (1 : UInt64) ||| ((b &&& (255 : UInt64)) <<< (3 : UInt64))
private def reqExit (c : UInt64) : UInt64 :=
  (3 : UInt64) ||| ((c &&& (255 : UInt64)) <<< (3 : UInt64))
private def reqYield : UInt64 := 5
private def reqRtOp (op : UInt64) : UInt64 :=
  (6 : UInt64) ||| ((op &&& (255 : UInt64)) <<< (3 : UInt64))
private def reqBufPut (b : UInt64) : UInt64 :=
  (7 : UInt64) ||| ((b &&& (255 : UInt64)) <<< (3 : UInt64))

private def mkSt (phase idx : UInt64) : UInt64 :=
  (phase &&& (15 : UInt64)) ||| ((idx &&& (127 : UInt64)) <<< (4 : UInt64))

private def isZero64 (x : UInt64) : Bool :=
  match x.toNat with
  | 0 => true
  | _ + 1 => false

private def eq64 (a b : UInt64) : Bool :=
  isZero64 (a ^^^ b)

private def lt63 (a b : UInt64) : Bool :=
  match ((a - b) >>> (63 : UInt64)).toNat with
  | 0 => false
  | _ + 1 => true

/-! ## 1. Pure-Lean Zero-Copy Producer (`producerStep`) -/

-- "ZERO-COPY FROZEN FROM LEAN!" (27 bytes)
private def frozenPayloadChar (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 90 else bif eq64 i 1 then 69 else bif eq64 i 2 then 82
  else bif eq64 i 3 then 79 else bif eq64 i 4 then 45 else bif eq64 i 5 then 67
  else bif eq64 i 6 then 79 else bif eq64 i 7 then 80 else bif eq64 i 8 then 89
  else bif eq64 i 9 then 32 else bif eq64 i 10 then 70 else bif eq64 i 11 then 82
  else bif eq64 i 12 then 79 else bif eq64 i 13 then 90 else bif eq64 i 14 then 69
  else bif eq64 i 15 then 78 else bif eq64 i 16 then 32 else bif eq64 i 17 then 70
  else bif eq64 i 18 then 82 else bif eq64 i 19 then 79 else bif eq64 i 20 then 77
  else bif eq64 i 21 then 32 else bif eq64 i 22 then 76 else bif eq64 i 23 then 69
  else bif eq64 i 24 then 65 else bif eq64 i 25 then 78 else 33

-- "UNIQUE OWNED FROM LEAN!" (23 bytes)
private def ownedPayloadChar (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 85 else bif eq64 i 1 then 78 else bif eq64 i 2 then 73
  else bif eq64 i 3 then 81 else bif eq64 i 4 then 85 else bif eq64 i 5 then 69
  else bif eq64 i 6 then 32 else bif eq64 i 7 then 79 else bif eq64 i 8 then 87
  else bif eq64 i 9 then 78 else bif eq64 i 10 then 69 else bif eq64 i 11 then 68
  else bif eq64 i 12 then 32 else bif eq64 i 13 then 70 else bif eq64 i 14 then 82
  else bif eq64 i 15 then 79 else bif eq64 i 16 then 77 else bif eq64 i 17 then 32
  else bif eq64 i 18 then 76 else bif eq64 i 19 then 69 else bif eq64 i 20 then 65
  else bif eq64 i 21 then 78 else 33

-- "lean-prod: send FROZEN ptr=" (27 bytes)
private def prodLog1Char (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 108 else bif eq64 i 1 then 101 else bif eq64 i 2 then 97
  else bif eq64 i 3 then 110 else bif eq64 i 4 then 45 else bif eq64 i 5 then 112
  else bif eq64 i 6 then 114 else bif eq64 i 7 then 111 else bif eq64 i 8 then 100
  else bif eq64 i 9 then 58 else bif eq64 i 10 then 32 else bif eq64 i 11 then 115
  else bif eq64 i 12 then 101 else bif eq64 i 13 then 110 else bif eq64 i 14 then 100
  else bif eq64 i 15 then 32 else bif eq64 i 16 then 70 else bif eq64 i 17 then 82
  else bif eq64 i 18 then 79 else bif eq64 i 19 then 90 else bif eq64 i 20 then 69
  else bif eq64 i 21 then 78 else bif eq64 i 22 then 32 else bif eq64 i 23 then 112
  else bif eq64 i 24 then 116 else bif eq64 i 25 then 114 else 61

-- "lean-prod: send OWNED  ptr=" (27 bytes)
private def prodLog2Char (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 108 else bif eq64 i 1 then 101 else bif eq64 i 2 then 97
  else bif eq64 i 3 then 110 else bif eq64 i 4 then 45 else bif eq64 i 5 then 112
  else bif eq64 i 6 then 114 else bif eq64 i 7 then 111 else bif eq64 i 8 then 100
  else bif eq64 i 9 then 58 else bif eq64 i 10 then 32 else bif eq64 i 11 then 115
  else bif eq64 i 12 then 101 else bif eq64 i 13 then 110 else bif eq64 i 14 then 100
  else bif eq64 i 15 then 32 else bif eq64 i 16 then 79 else bif eq64 i 17 then 87
  else bif eq64 i 18 then 78 else bif eq64 i 19 then 69 else bif eq64 i 20 then 68
  else bif eq64 i 21 then 32 else bif eq64 i 22 then 32 else bif eq64 i 23 then 112
  else bif eq64 i 24 then 116 else bif eq64 i 25 then 114 else 61

private def producerStepU64 (s ev : UInt64) : UInt64 :=
  let ph := s &&& (15 : UInt64)
  let idx := (s >>> (4 : UInt64)) &&& (127 : UInt64)
  bif eq64 ph 0 then
    -- Stage 27-byte frozen payload into 64 KiB slab
    let ch := frozenPayloadChar idx
    bif lt63 idx (26 : UInt64) then pack (mkSt 0 (idx + 1)) (reqBufPut ch)
    else pack (mkSt 1 0) (reqBufPut ch)
  else bif eq64 ph 1 then
    -- Print "lean-prod: send FROZEN ptr="
    let ch := prodLog1Char idx
    bif lt63 idx (26 : UInt64) then pack (mkSt 1 (idx + 1)) (reqWrite1 ch)
    else pack (mkSt 2 0) (reqWrite1 ch)
  else bif eq64 ph 2 then
    -- Print exact 64-bit pointer of tx_slab
    pack (mkSt 3 0) (reqRtOp 9)
  else bif eq64 ph 3 then
    -- Newline
    pack (mkSt 4 0) (reqWrite1 10)
  else bif eq64 ph 4 then
    -- Freeze slab (PF_R) and zero-copy send over chan0 (`IXOS_MSG_FROZEN`)
    pack (mkSt 5 0) (reqRtOp 0)
  else bif eq64 ph 5 then
    -- Cooperative yield so consumer can run on sibling core
    pack (mkSt 6 0) reqYield
  else bif eq64 ph 6 then
    -- Stage 23-byte owned payload into fresh 64 KiB slab
    let ch := ownedPayloadChar idx
    bif lt63 idx (22 : UInt64) then pack (mkSt 6 (idx + 1)) (reqBufPut ch)
    else pack (mkSt 7 0) (reqBufPut ch)
  else bif eq64 ph 7 then
    -- Print "lean-prod: send OWNED  ptr="
    let ch := prodLog2Char idx
    bif lt63 idx (26 : UInt64) then pack (mkSt 7 (idx + 1)) (reqWrite1 ch)
    else pack (mkSt 8 0) (reqWrite1 ch)
  else bif eq64 ph 8 then
    pack (mkSt 9 0) (reqRtOp 9)
  else bif eq64 ph 9 then
    pack (mkSt 10 0) (reqWrite1 10)
  else bif eq64 ph 10 then
    -- Zero-copy unique (!) ownership transfer over chan0 (`IXOS_MSG_OWNED`)
    pack (mkSt 11 0) (reqRtOp 1)
  else bif eq64 ph 11 then
    -- Wait for consumer's ack on chan1 so chan0 stays open until consumer finishes reading
    pack (mkSt 12 0) (reqRtOp 12)
  else bif eq64 ph 12 then
    bif isZero64 ev then pack 0 (reqExit 0)
    else pack (mkSt 13 0) (reqRtOp 4)
  else
    pack 0 (reqExit 0)

/-- Certified pure-Lean zero-copy IPC producer SIP. -/
def producerStep (state event : Nat) : Nat :=
  (producerStepU64 state.toUInt64 event.toUInt64).toNat

/-! ## 2. Pure-Lean Zero-Copy Consumer (`consumerStep`) -/

-- "lean-cons: recv FROZEN ptr=" (27 bytes)
private def consLog1Char (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 108 else bif eq64 i 1 then 101 else bif eq64 i 2 then 97
  else bif eq64 i 3 then 110 else bif eq64 i 4 then 45 else bif eq64 i 5 then 99
  else bif eq64 i 6 then 111 else bif eq64 i 7 then 110 else bif eq64 i 8 then 115
  else bif eq64 i 9 then 58 else bif eq64 i 10 then 32 else bif eq64 i 11 then 114
  else bif eq64 i 12 then 101 else bif eq64 i 13 then 99 else bif eq64 i 14 then 118
  else bif eq64 i 15 then 32 else bif eq64 i 16 then 70 else bif eq64 i 17 then 82
  else bif eq64 i 18 then 79 else bif eq64 i 19 then 90 else bif eq64 i 20 then 69
  else bif eq64 i 21 then 78 else bif eq64 i 22 then 32 else bif eq64 i 23 then 112
  else bif eq64 i 24 then 116 else bif eq64 i 25 then 114 else 61

-- "lean-cons: recv OWNED  ptr=" (27 bytes)
private def consLog2Char (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 108 else bif eq64 i 1 then 101 else bif eq64 i 2 then 97
  else bif eq64 i 3 then 110 else bif eq64 i 4 then 45 else bif eq64 i 5 then 99
  else bif eq64 i 6 then 111 else bif eq64 i 7 then 110 else bif eq64 i 8 then 115
  else bif eq64 i 9 then 58 else bif eq64 i 10 then 32 else bif eq64 i 11 then 114
  else bif eq64 i 12 then 101 else bif eq64 i 13 then 99 else bif eq64 i 14 then 118
  else bif eq64 i 15 then 32 else bif eq64 i 16 then 79 else bif eq64 i 17 then 87
  else bif eq64 i 18 then 78 else bif eq64 i 19 then 69 else bif eq64 i 20 then 68
  else bif eq64 i 21 then 32 else bif eq64 i 22 then 32 else bif eq64 i 23 then 112
  else bif eq64 i 24 then 116 else bif eq64 i 25 then 114 else 61

-- " text=\"" (7 bytes)
private def textTagChar (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 32 else bif eq64 i 1 then 116 else bif eq64 i 2 then 101
  else bif eq64 i 3 then 120 else bif eq64 i 4 then 116 else bif eq64 i 5 then 61
  else 34

private def consumerStepU64 (s ev : UInt64) : UInt64 :=
  let ph := s &&& (15 : UInt64)
  let idx := (s >>> (4 : UInt64)) &&& (127 : UInt64)
  -- round = 0 for FROZEN message (ph 0..6), round = 1 for OWNED message (ph 7..13)
  bif eq64 ph 0 then
    -- Block-recv FROZEN message on chan0
    pack (mkSt 1 0) (reqRtOp 2)
  else bif eq64 ph 1 then
    -- Fail closed if recv failed on first character; otherwise print "lean-cons: recv FROZEN ptr="
    bif (eq64 idx 0 && isZero64 ev) then pack 0 (reqExit 2)
    else
      let ch := consLog1Char idx
      bif lt63 idx (26 : UInt64) then pack (mkSt 1 (idx + 1)) (reqWrite1 ch)
      else pack (mkSt 2 0) (reqWrite1 ch)
  else bif eq64 ph 2 then
    -- Print exact 64-bit zero-copy rx_ptr
    pack (mkSt 3 0) (reqRtOp 9)
  else bif eq64 ph 3 then
    -- Print " text=\""
    let ch := textTagChar idx
    bif lt63 idx (6 : UInt64) then pack (mkSt 3 (idx + 1)) (reqWrite1 ch)
    else pack (mkSt 4 0) (reqWrite1 ch)
  else bif eq64 ph 4 then
    -- Read next byte directly from zero-copy rx_ptr
    pack (mkSt 5 0) (reqRtOp 3)
  else bif eq64 ph 5 then
    bif eq64 ev (256 : UInt64) then
      pack (mkSt 6 0) (reqWrite1 34) -- closing '"'
    else
      pack (mkSt 4 0) (reqWrite1 ev)
  else bif eq64 ph 6 then
    -- Newline, then drop frozen arena!
    bif eq64 idx 0 then pack (mkSt 6 1) (reqWrite1 10)
    else pack (mkSt 7 0) (reqRtOp 4)
  else bif eq64 ph 7 then
    -- Block-recv OWNED message on chan0
    pack (mkSt 8 0) (reqRtOp 2)
  else bif eq64 ph 8 then
    -- Fail closed if recv failed on first character
    bif (eq64 idx 0 && isZero64 ev) then pack 0 (reqExit 3)
    else
      let ch := consLog2Char idx
      bif lt63 idx (26 : UInt64) then pack (mkSt 8 (idx + 1)) (reqWrite1 ch)
      else pack (mkSt 9 0) (reqWrite1 ch)
  else bif eq64 ph 9 then
    pack (mkSt 10 0) (reqRtOp 9)
  else bif eq64 ph 10 then
    let ch := textTagChar idx
    bif lt63 idx (6 : UInt64) then pack (mkSt 10 (idx + 1)) (reqWrite1 ch)
    else pack (mkSt 11 0) (reqWrite1 ch)
  else bif eq64 ph 11 then
    pack (mkSt 12 0) (reqRtOp 3)
  else bif eq64 ph 12 then
    bif eq64 ev (256 : UInt64) then
      pack (mkSt 13 0) (reqWrite1 34)
    else
      pack (mkSt 11 0) (reqWrite1 ev)
  else bif eq64 ph 13 then
    bif eq64 idx 0 then pack (mkSt 13 1) (reqWrite1 10)
    else pack (mkSt 14 0) (reqRtOp 4)
  else bif eq64 ph 14 then
    -- Send zero-copy ack ("OK") back to producer on chan1
    bif eq64 idx 0 then pack (mkSt 14 1) (reqBufPut 79)
    else bif eq64 idx 1 then pack (mkSt 14 2) (reqBufPut 75)
    else pack (mkSt 15 0) (reqRtOp 11)
  else
    pack 0 (reqExit 0)

/-- Certified pure-Lean zero-copy IPC consumer SIP. -/
def consumerStep (state event : Nat) : Nat :=
  (consumerStepU64 state.toUInt64 event.toUInt64).toNat

/-! ## 3. Pure-Lean Dynamic Launcher SIP (`launcherStep`) -/

-- Target 1: "5555...0001 30" (64 hex chars + " 30" = 67 bytes)
private def fibSpawnChar (i : UInt64) : UInt64 :=
  bif lt63 i (60 : UInt64) then 53 -- '5'
  else bif eq64 i 60 then 48 -- '0'
  else bif eq64 i 61 then 48 -- '0'
  else bif eq64 i 62 then 48 -- '0'
  else bif eq64 i 63 then 49 -- '1'
  else bif eq64 i 64 then 32 -- ' '
  else bif eq64 i 65 then 51 -- '3'
  else 48                    -- '0'

-- Target 2: "5555...0002 spawned by grounded lean" (64 + 24 = 88 bytes)
private def echoSpawnChar (i : UInt64) : UInt64 :=
  bif lt63 i (60 : UInt64) then 53 -- '5'
  else bif eq64 i 60 then 48
  else bif eq64 i 61 then 48
  else bif eq64 i 62 then 48
  else bif eq64 i 63 then 50 -- '2'
  else bif eq64 i 64 then 32 -- ' '
  else bif eq64 i 65 then 115 -- 's'
  else bif eq64 i 66 then 112 -- 'p'
  else bif eq64 i 67 then 97  -- 'a'
  else bif eq64 i 68 then 119 -- 'w'
  else bif eq64 i 69 then 110 -- 'n'
  else bif eq64 i 70 then 101 -- 'e'
  else bif eq64 i 71 then 100 -- 'd'
  else bif eq64 i 72 then 32  -- ' '
  else bif eq64 i 73 then 98  -- 'b'
  else bif eq64 i 74 then 121 -- 'y'
  else bif eq64 i 75 then 32  -- ' '
  else bif eq64 i 76 then 103 -- 'g'
  else bif eq64 i 77 then 114 -- 'r'
  else bif eq64 i 78 then 111 -- 'o'
  else bif eq64 i 79 then 117 -- 'u'
  else bif eq64 i 80 then 110 -- 'n'
  else bif eq64 i 81 then 100 -- 'd'
  else bif eq64 i 82 then 101 -- 'e'
  else bif eq64 i 83 then 100 -- 'd'
  else bif eq64 i 84 then 32  -- ' '
  else bif eq64 i 85 then 108 -- 'l'
  else bif eq64 i 86 then 101 -- 'e'
  else bif eq64 i 87 then 97  -- 'a'
  else 110                    -- 'n'

-- "lean-launcher: lookup OK, spawned fib(30) & echo!\n" (50 bytes)
private def launchMsgChar (i : UInt64) : UInt64 :=
  bif eq64 i 0 then 108 else bif eq64 i 1 then 101 else bif eq64 i 2 then 97
  else bif eq64 i 3 then 110 else bif eq64 i 4 then 45 else bif eq64 i 5 then 108
  else bif eq64 i 6 then 97 else bif eq64 i 7 then 117 else bif eq64 i 8 then 110
  else bif eq64 i 9 then 99 else bif eq64 i 10 then 104 else bif eq64 i 11 then 101
  else bif eq64 i 12 then 114 else bif eq64 i 13 then 58 else bif eq64 i 14 then 32
  else bif eq64 i 15 then 108 else bif eq64 i 16 then 111 else bif eq64 i 17 then 111
  else bif eq64 i 18 then 107 else bif eq64 i 19 then 117 else bif eq64 i 20 then 112
  else bif eq64 i 21 then 32 else bif eq64 i 22 then 79 else bif eq64 i 23 then 75
  else bif eq64 i 24 then 44 else bif eq64 i 25 then 32 else bif eq64 i 26 then 115
  else bif eq64 i 27 then 112 else bif eq64 i 28 then 97 else bif eq64 i 29 then 119
  else bif eq64 i 30 then 110 else bif eq64 i 31 then 101 else bif eq64 i 32 then 100
  else bif eq64 i 33 then 32 else bif eq64 i 34 then 102 else bif eq64 i 35 then 105
  else bif eq64 i 36 then 98 else bif eq64 i 37 then 40 else bif eq64 i 38 then 51
  else bif eq64 i 39 then 48 else bif eq64 i 40 then 41 else bif eq64 i 41 then 32
  else bif eq64 i 42 then 38 else bif eq64 i 43 then 32 else bif eq64 i 44 then 101
  else bif eq64 i 45 then 99 else bif eq64 i 46 then 104 else bif eq64 i 47 then 111
  else bif eq64 i 48 then 33 else 10

private def launcherStepU64 (s ev : UInt64) : UInt64 :=
  let ph := s &&& (15 : UInt64)
  let idx := (s >>> (4 : UInt64)) &&& (127 : UInt64)
  bif eq64 ph 0 then
    -- Stage 64-hex targetAddr of LeanStepApps.fibStep for lookupBuf
    let ch := fibSpawnChar idx
    bif lt63 idx (63 : UInt64) then pack (mkSt 0 (idx + 1)) (reqBufPut ch)
    else pack (mkSt 1 0) (reqBufPut ch)
  else bif eq64 ph 1 then
    -- Query Monitor Function Registry (`ixos_lookup_entry`)
    pack (mkSt 2 0) (reqRtOp 5)
  else bif eq64 ph 2 then
    -- Fail with exit 2 if not loaded; otherwise stage "5555...0001 30" for spawnBuf
    bif isZero64 ev then pack 0 (reqExit 2)
    else pack (mkSt 3 0) reqYield
  else bif eq64 ph 3 then
    let ch := fibSpawnChar idx
    bif lt63 idx (66 : UInt64) then pack (mkSt 3 (idx + 1)) (reqBufPut ch)
    else pack (mkSt 4 0) (reqBufPut ch)
  else bif eq64 ph 4 then
    -- Spawn LeanStepApps.fibStep(30) directly from pure Lean!
    pack (mkSt 5 0) (reqRtOp 6)
  else bif eq64 ph 5 then
    -- Check fibStep spawn result (`ev >= 1`), then yield to stage echoStep!
    bif isZero64 ev then pack 0 (reqExit 3)
    else pack (mkSt 6 0) reqYield
  else bif eq64 ph 6 then
    -- Stage "5555...0002 spawned by grounded lean" (89 bytes, idx 0..88)
    let ch := echoSpawnChar idx
    bif lt63 idx (88 : UInt64) then pack (mkSt 6 (idx + 1)) (reqBufPut ch)
    else pack (mkSt 7 0) (reqBufPut ch)
  else bif eq64 ph 7 then
    -- Spawn LeanStepApps.echoStep directly from pure Lean!
    pack (mkSt 8 0) (reqRtOp 6)
  else bif eq64 ph 8 then
    bif isZero64 ev then pack 0 (reqExit 4)
    else pack (mkSt 9 0) reqYield
  else bif eq64 ph 9 then
    -- Print confirmation
    let ch := launchMsgChar idx
    bif lt63 idx (49 : UInt64) then pack (mkSt 9 (idx + 1)) (reqWrite1 ch)
    else pack (mkSt 10 0) (reqWrite1 ch)
  else
    pack 0 (reqExit 0)

/-- Certified pure-Lean SIP that verifies and spawns sibling pure-Lean SIPs dynamically. -/
def launcherStep (state event : Nat) : Nat :=
  (launcherStepU64 state.toUInt64 event.toUInt64).toNat

end LeanIpcApps
