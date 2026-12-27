import IxOS.Format
import IxOS.ElfPack
import IxOS.StandaloneElf
import IxOS.NetBlake3
import IxOS.AdmissionVerify

/-!
# `ixos-compile`: `.ixsip` Compiler / Packager & Optional Standalone ELF64 CLI

Usage:
  ixos-compile pack <input.o> -o <out.ixsip>
      [--entry <sym>[=<hex64>][:pure|:monadic|:step|:actor]]...
      [--param <word|frozen|owned|chan-send|chan-recv>:<hex64>]...
      [--ret <hex64>]
      [--init <sym>] [--min-stack <bytes>]
      [--isa base|sse42|avx2|scalar] [--policy immortal|zero-rc|plain-rc]
      [--sign-recheck <ed25519SeedHex64>]
      [--stark-proof <vkHex64> <claimFile> <proofFile>]
      [--standalone-elf <out.elf>]
  ixos-compile keygen <ed25519SeedHex64>
  ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx <N>]
  ixos-compile inspect <in.ixsip>
-/

set_option autoImplicit false

namespace IxOSCompile

open IxOS
open IxOS.Format
open IxOS.ElfPack

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexU64? (s : String) : Option UInt64 := Id.run do
  if s.length != 16 then return none
  let mut acc : UInt64 := 0
  for c in s.toList do
    match hexDigit? c with
    | none => return none
    | some d => acc := (acc <<< 4) ||| UInt64.ofNat d
  return some acc

/-- Parse a 64-character hex string (optional `0x` prefix) into a 256-bit `Digest`. -/
def parseDigestHex? (raw : String) : Option Digest := do
  let s := if raw.startsWith "0x" || raw.startsWith "0X" then (raw.drop 2).toString else raw
  if s.length != 64 then none
  let w0 ← parseHexU64? (s.take 16).toString
  let w1 ← parseHexU64? ((s.drop 16).take 16).toString
  let w2 ← parseHexU64? ((s.drop 32).take 16).toString
  let w3 ← parseHexU64? ((s.drop 48).take 16).toString
  return { w0, w1, w2, w3 }

/-- Parse a 64-character hex string (optional `0x` prefix) into 32 raw bytes
(standard RFC 8032 byte order for Ed25519 seeds). -/
def parseHexBytes32? (raw : String) : Option (List UInt8) :=
  let s := if raw.startsWith "0x" || raw.startsWith "0X" then (raw.drop 2).toString else raw
  let chars := s.toList
  if chars.length != 64 then none
  else
    let rec go (acc : List UInt8) : List Char → Option (List UInt8)
      | [] => some acc.reverse
      | c1 :: c2 :: rest =>
        match hexDigit? c1, hexDigit? c2 with
        | some hi, some lo => go (UInt8.ofNat (hi * 16 + lo) :: acc) rest
        | _, _ => none
      | _ => none
    go [] chars

private def u64ToHex16 (v : UInt64) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut out : List Char := []
  let mut x := v
  for _ in List.range 16 do
    let nib := (x &&& 0xF).toNat
    out := hex[nib]! :: out
    x := x >>> 4
  return String.ofList out

def digestToHex (d : Digest) : String :=
  u64ToHex16 d.w0 ++ u64ToHex16 d.w1 ++ u64ToHex16 d.w2 ++ u64ToHex16 d.w3

/-- Parse `--entry <sym>[=<hex64>][:pure|:monadic|:step|:actor]`. -/
private def parseEntryArg (spec : String) : Except String ExportRequest := do
  let (lhs, kind) :=
    if spec.endsWith ":pure" then ((spec.dropEnd 5).toString, EntryKind.pure)
    else if spec.endsWith ":monadic" then ((spec.dropEnd 8).toString, EntryKind.monadic)
    else if spec.endsWith ":step" then ((spec.dropEnd 5).toString, EntryKind.monadicStep)
    else if spec.endsWith ":actor" then ((spec.dropEnd 6).toString, EntryKind.actor)
    else (spec, EntryKind.monadic)
  match lhs.splitOn "=" with
  | [sym] =>
    return { symbol := sym, targetAddr := devDigestOfName sym, kind := kind }
  | [sym, hex] =>
    match parseDigestHex? hex with
    | some d => return { symbol := sym, targetAddr := d, kind := kind }
    | none => throw s!"invalid 64-hex targetAddr '{hex}' in --entry {spec}"
  | _ => throw s!"invalid --entry syntax '{spec}'"

/-- Parse `--param <word|frozen|owned|chan-send|chan-recv>:<hex64>` for the previous `--entry`. -/
private def parseParamArg (spec : String) : Except String ParamSpec := do
  match spec.splitOn ":" with
  | [kindStr, hex] =>
    let some d := parseDigestHex? hex
      | throw s!"invalid 64-hex typeAddr '{hex}' in --param {spec}"
    match kindStr with
    | "word"      => return .inlineWord d
    | "frozen"    => return .frozen d
    | "owned"     => return .owned d
    | "chan-send" => return .chanSend d
    | "chan-recv" => return .chanRecv d
    | _ => throw s!"unknown param kind '{kindStr}' (expected word|frozen|owned|chan-send|chan-recv)"
  | _ => throw s!"invalid --param syntax '{spec}' (expected <kind>:<hex64>)"

private def appendParamToLast (ps : List ExportRequest) (p : ParamSpec) :
    Except String (List ExportRequest) :=
  match ps.reverse with
  | [] => throw "--param must follow an --entry flag"
  | last :: revInit =>
    let last' := { last with params := last.params ++ [p] }
    return (last' :: revInit).reverse

private def setRetOnLast (ps : List ExportRequest) (rt : Digest) :
    Except String (List ExportRequest) :=
  match ps.reverse with
  | [] => throw "--ret must follow an --entry flag"
  | last :: revInit =>
    let last' := { last with retType := rt }
    return (last' :: revInit).reverse

private def chmodExec (path : System.FilePath) : IO Unit := do
  let _ ← IO.Process.output { cmd := "chmod", args := #["0755", path.toString] }

private def cmdPack (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: ixos-compile pack <in.o> -o <out.ixsip> [--entry sym[=hex64][:pure|:monadic]] [--sign-recheck <seedHex64>] [--stark-proof <vkHex64> <claimFile> <proofFile>] [--standalone-elf <out.elf>]"
    return 2
  | inPath :: rest =>
    let mut outPath? : Option String := none
    let mut elfPath? : Option String := none
    let mut signSeed? : Option (List UInt8) := none
    let mut starkSpec? : Option (Digest × String × String) := none
    let mut opts : PackOptions := {}
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | "-o" :: p :: tl | "--out" :: p :: tl =>
        outPath? := some p; rem := tl
      | "--standalone-elf" :: p :: tl =>
        elfPath? := some p; rem := tl
      | "--entry" :: spec :: tl =>
        match parseEntryArg spec with
        | .ok req => opts := { opts with exports := opts.exports ++ [req] }; rem := tl
        | .error e => IO.eprintln s!"error: {e}"; return 2
      | "--param" :: spec :: tl =>
        match parseParamArg spec with
        | .error e => IO.eprintln s!"error: {e}"; return 2
        | .ok p =>
          match appendParamToLast opts.exports p with
          | .ok ex' => opts := { opts with exports := ex' }; rem := tl
          | .error e => IO.eprintln s!"error: {e}"; return 2
      | "--ret" :: hex :: tl =>
        match parseDigestHex? hex with
        | none => IO.eprintln s!"error: invalid 64-hex typeAddr '{hex}' in --ret"; return 2
        | some d =>
          match setRetOnLast opts.exports d with
          | .ok ex' => opts := { opts with exports := ex' }; rem := tl
          | .error e => IO.eprintln s!"error: {e}"; return 2
      | "--init" :: sym :: tl =>
        opts := { opts with initSymbol? := some sym }; rem := tl
      | "--min-stack" :: nStr :: tl =>
        match nStr.toNat? with
        | some n => opts := { opts with minStackBytes := UInt32.ofNat n }; rem := tl
        | none => IO.eprintln s!"error: invalid --min-stack '{nStr}'"; return 2
      | "--isa" :: isaStr :: tl =>
        let isa? : Option IsaTier := match isaStr with
          | "base" => some .x86_64_base
          | "sse42" => some .x86_64_sse42
          | "avx2" => some .x86_64_avx2
          | "scalar" => some .x86_64_scalarOnly
          | _ => none
        match isa? with
        | some isa => opts := { opts with isa := isa }; rem := tl
        | none => IO.eprintln s!"error: invalid --isa '{isaStr}'"; return 2
      | "--policy" :: polStr :: tl =>
        let pol? : Option CompilePolicyTag := match polStr with
          | "immortal" => some .immortal
          | "zero-rc" => some .zeroRc
          | "plain-rc" => some .plainRc
          | _ => none
        match pol? with
        | some p => opts := { opts with policy := p }; rem := tl
        | none => IO.eprintln s!"error: invalid --policy '{polStr}'"; return 2
      | "--sign-recheck" :: seedHex :: tl =>
        match parseHexBytes32? seedHex with
        | some seedBytes => signSeed? := some seedBytes; rem := tl
        | none =>
          IO.eprintln s!"error: invalid 64-hex Ed25519 seed '{seedHex}' in --sign-recheck"
          return 2
      | "--sign-recheck" :: [] =>
        IO.eprintln "error: missing 64-hex Ed25519 seed after --sign-recheck"; return 2
      | "--stark-proof" :: vkHex :: claimFile :: proofFile :: tl =>
        match parseDigestHex? vkHex with
        | some vk => starkSpec? := some (vk, claimFile, proofFile); rem := tl
        | none =>
          IO.eprintln s!"error: invalid 64-hex vkHash '{vkHex}' in --stark-proof"
          return 2
      | "--stark-proof" :: _ =>
        IO.eprintln "error: --stark-proof requires <vkHex64> <claimFile> <proofFile>"; return 2
      | flag :: _ =>
        IO.eprintln s!"error: unknown flag '{flag}'"; return 2
      | [] => break

    if signSeed?.isSome && starkSpec?.isSome then
      IO.eprintln "error: cannot combine --sign-recheck and --stark-proof"
      return 2
    let some outPath := outPath?
      | do IO.eprintln "error: missing required -o <out.ixsip>"; return 2
    let objBytes ← IO.FS.readBinFile inPath
    match packElfObject objBytes opts with
    | .error e =>
      IO.eprintln s!"pack failed: {e}"
      return 1
    | .ok (img0, names) =>
      let codeHash := NetBlake3.blake3DigestOfList (canonicalImageBytes img0)
      let (img, extraLine?) ←
        match signSeed?, starkSpec? with
        | some seedBytes, none =>
          let claim := AdmissionVerify.digestToBytesLe32 codeHash
          let (pubDigest, sig64) := AdmissionVerify.signRecheckEd25519 seedBytes codeHash claim
          pure ({ img0 with proof := .recheckCert claim sig64 },
                some s!"  pinnedVk={digestToHex pubDigest}")
        | none, some (vk, claimFile, proofFile) =>
          let claimRaw ← IO.FS.readBinFile claimFile
          let proofRaw ← IO.FS.readBinFile proofFile
          let claim := claimRaw.data.toList
          let proof := proofRaw.data.toList
          pure ({ img0 with proof := .starkProof claim vk proof },
                some s!"  starkVk={digestToHex vk} claimBytes={claim.length} proofBytes={proof.length}")
        | _, _ => pure (img0, none)
      let encoded := ByteArray.mk (encodeImage img).toArray
      IO.FS.writeBinFile outPath encoded
      IO.println s!"Wrote {outPath} ({encoded.size} bytes, .text={img.text.length}B, .rodata={img.rodata.length}B, relocs={img.relocs.length}, entries={img.entries.length}, proofTag={img.proof.tag})"
      IO.println s!"  codeHash={digestToHex codeHash}"
      match extraLine? with
      | some ln => IO.println ln
      | none => pure ()
      for (sym, ta) in names do
        IO.println s!"  entry {sym} -> {digestToHex ta}"
      match elfPath? with
      | none => return 0
      | some elfPath =>
        match StandaloneElf.emitStandaloneElf img 0 with
        | .error e =>
          IO.eprintln s!"standalone ELF emit failed: {e}"
          return 1
        | .ok elfBytes =>
          IO.FS.writeBinFile elfPath elfBytes
          chmodExec elfPath
          IO.println s!"Wrote standalone static ELF64 {elfPath} ({elfBytes.size} bytes)"
          return 0

private def cmdKeygen (args : List String) : IO UInt32 := do
  match args with
  | [seedHex] =>
    match parseHexBytes32? seedHex with
    | none =>
      IO.eprintln s!"error: invalid 64-hex Ed25519 seed '{seedHex}'"
      return 2
    | some seedBytes =>
      let pubDigest := AdmissionVerify.recheckPublicKeyDigest seedBytes
      IO.println (digestToHex pubDigest)
      return 0
  | _ =>
    IO.eprintln "usage: ixos-compile keygen <ed25519SeedHex64>"
    return 2

private def cmdElf (args : List String) : IO UInt32 := do
  match args with
  | inPath :: "-o" :: outPath :: rest =>
    let entryIdx := match rest with
      | ["--entry-idx", nStr] => nStr.toNat?.getD 0
      | _ => 0
    let raw ← IO.FS.readBinFile inPath
    match decodeImage raw.data.toList with
    | none => IO.eprintln s!"error: failed to decode .ixsip '{inPath}'"; return 1
    | some img =>
      match StandaloneElf.emitStandaloneElf img entryIdx with
      | .error e => IO.eprintln s!"error: {e}"; return 1
      | .ok elfBytes =>
        IO.FS.writeBinFile outPath elfBytes
        chmodExec outPath
        IO.println s!"Wrote standalone static ELF64 {outPath} ({elfBytes.size} bytes)"
        return 0
  | _ =>
    IO.eprintln "usage: ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx N]"
    return 2

private def cmdInspect (args : List String) : IO UInt32 := do
  match args with
  | [inPath] =>
    let raw ← IO.FS.readBinFile inPath
    match decodeImage raw.data.toList with
    | none => IO.eprintln s!"invalid .ixsip wire format: {inPath}"; return 1
    | some img =>
      let codeHash := NetBlake3.blake3DigestOfList (canonicalImageBytes img)
      let proofSummary :=
        match img.proof with
        | .devUnsigned => "devUnsigned"
        | .recheckCert claim cert =>
          s!"recheckCert(claim={claim.length}B, cert={cert.length}B)"
        | .starkProof claim vk proof =>
          s!"starkProof(vk={digestToHex vk}, claim={claim.length}B, proof={proof.length}B)"
      IO.println s!"file: {inPath} ({raw.size} bytes)"
      IO.println s!"  codeHash={digestToHex codeHash}"
      IO.println s!"  valid={validateImage img} version={img.version} isa={repr img.isa} policy={repr img.policy}"
      IO.println s!"  initOffset={img.initOffset} minStack={img.minStackBytes} .text={img.text.length}B .rodata={img.rodata.length}B"
      IO.println s!"  relocs={img.relocs.length} boundaryTypes={img.boundaryTypes.length} proofTag={img.proof.tag} proof={proofSummary}"
      for e in img.entries do
        IO.println s!"  entry target={digestToHex e.targetAddr} off={e.textOffset} kind={repr e.kind} params={e.params.length}"
      return 0
  | _ =>
    IO.eprintln "usage: ixos-compile inspect <in.ixsip>"
    return 2

end IxOSCompile

def main (args : List String) : IO UInt32 :=
  match args with
  | "pack" :: rest    => IxOSCompile.cmdPack rest
  | "keygen" :: rest  => IxOSCompile.cmdKeygen rest
  | "elf" :: rest     => IxOSCompile.cmdElf rest
  | "inspect" :: rest => IxOSCompile.cmdInspect rest
  | _ => do
    IO.eprintln "ixos-compile: .ixsip compiler & standalone static ELF64 emitter"
    IO.eprintln "  ixos-compile pack <in.o> -o <out.ixsip> [--entry sym[=hex64][:pure|:monadic]] [--sign-recheck <seedHex64>] [--stark-proof <vkHex64> <claimFile> <proofFile>] [--standalone-elf <out.elf>]"
    IO.eprintln "  ixos-compile keygen <ed25519SeedHex64>"
    IO.eprintln "  ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx N]"
    IO.eprintln "  ixos-compile inspect <in.ixsip>"
    return 2
