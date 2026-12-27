import IxOS.SelfHost.WireBuf
import IxOS.ElfPack

/-!
# Self-Hosted Compiler Stage 9: Optional `.ixsip` Packaging (`.o` → `.ixsip`)

100% pure, ZERO-`NatLib` packaging stage invoked ONLY when `--ixsip` (`cmd == 1`) is passed.
Decodes `(packTail, elfBytes)` from Stage 8 (`StageEmit`) and emits a validated `.ixsip` image
via `IxOS.ElfPack`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StagePack

open IxOS.SelfHost.WireBuf

private def readDigestLE (b : ByteArray) (off : Nat) : Option IxOS.Digest :=
  match readU64LE b off, readU64LE b (off + 8), readU64LE b (off + 16), readU64LE b (off + 24) with
  | some w0, some w1, some w2, some w3 => some { w0, w1, w2, w3 }
  | _, _, _, _ => none

private def parsePackEntriesLoop (b : ByteArray) :
    Nat → Nat → List IxOS.ElfPack.ExportRequest →
      Except String (List IxOS.ElfPack.ExportRequest × Nat)
  | 0, off, acc => .ok (acc.reverse, off)
  | n + 1, off, acc =>
    match readU16LE b off with
    | none => .error "truncated pack entry symbol length"
    | some symLen =>
      let off1 := off + 2
      if off1 + symLen + 33 > b.size then .error "truncated pack entry"
      else match String.fromUTF8? (b.extract off1 (off1 + symLen)) with
        | none => .error "invalid UTF-8 in pack entry symbol"
        | some sym =>
          let off2 := off1 + symLen
          match readDigestLE b off2 with
          | none => .error "truncated pack entry digest"
          | some digest =>
            let kind : IxOS.EntryKind := match b.get! (off2 + 32) with
              | 0 => .pure | 1 => .monadic | 2 => .monadicStep | 3 => .actor | _ => .monadic
            let req : IxOS.ElfPack.ExportRequest := { symbol := sym, targetAddr := digest, kind }
            parsePackEntriesLoop b n (off2 + 33) (req :: acc)

private def parsePackOptions (tail : ByteArray) : Except String IxOS.ElfPack.PackOptions :=
  if tail.size == 0 then .ok ({} : IxOS.ElfPack.PackOptions)
  else match readU16LE tail 0 with
    | none => .error "truncated pack entry count"
    | some numEntries =>
      match parsePackEntriesLoop tail numEntries 2 [] with
      | .error e => .error e
      | .ok (entries, off1) =>
        let initRes : Except String (Option String × Nat) :=
          match readU16LE tail off1 with
          | none => .ok (some "cx_init", off1)
          | some ilen =>
            if ilen == 0 then .ok (none, off1 + 2)
            else if off1 + 2 + ilen > tail.size then .error "truncated init symbol"
            else match String.fromUTF8? (tail.extract (off1 + 2) (off1 + 2 + ilen)) with
              | none => .error "invalid UTF-8 init symbol"
              | some s => .ok (some s, off1 + 2 + ilen)
        match initRes with
        | .error e => .error e
        | .ok (initSym?, off2) =>
          let minStack := (readU32LE tail off2).getD 65536
          .ok {
            initSymbol? := initSym?
            minStackBytes := UInt32.ofNat minStack
            exports := entries }

private def handlePack (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match rBytes req 0 with
  | .err e => .error (2, e)
  | .ok packTail o1 =>
    match rBytes req o1 with
    | .err e => .error (2, e)
    | .ok elfBytes _ =>
      match parsePackOptions packTail with
      | .error e => .error (2, e)
      | .ok packOpts =>
        match IxOS.ElfPack.packElfObject elfBytes packOpts with
        | .error e => .error (1, e)
        | .ok (img, _) =>
          let sipBytes := IxOS.ElfPack.encodeImageBytes img
          let stats := s!"ixsip: packed {sipBytes.size}B ({img.entries.length} entries, {img.relocs.length} relocs)"
          .ok (stats, sipBytes)

def stagePackRun (req : ByteArray) : ByteArray :=
  match handlePack req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StagePack
