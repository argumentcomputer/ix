import IxCCSdm.DiffVec

/-!
# `ixcc-sdm-diff` — Full Intel SDM XML Differential Oracle Executable (`IxCCSdm.DiffMain`)

Cross-validates all:
- **345** `IxCC.X86.Op.rows` (explicitly reporting the **57 Sail-unmapped rows** from `docs/ixcc-x86.md:94`),
- **30** `IxCC.X86.Avx2.Avx2Instr` operations,
- **32** `IxCC.X86.Avx2.Avx512.Avx512Instr` operations,
- **8** `IxCC.X86.Avx2.Avx512.Ext.Avx512ExtInstr` NTT operations,
- and targeted architectural edge-case audits (`VZEROUPPER`, `GAP-1`, `GAP-12`, `kraken#302`)

against official Intel SDM XML semantics (`intel/SDM` commit `35eface1b7ee003a1cda95005ec5fd83de658a64`).
-/

set_option autoImplicit false

namespace IxCCSdm.Diff

structure FamilyStats where
  family : String
  total : Nat
  exact : Nat
  auditedRefinement : Nat
  sdmMismatchFound : Nat
  notInSdmXml : Nat
  totalCases : Nat
  deriving Repr, Inhabited

def summarizeFamily (name : String) (items : Array ItemResult) : FamilyStats := Id.run do
  let mut ex := 0
  let mut ref := 0
  let mut mis := 0
  let mut notIn := 0
  let mut cases := 0
  for it in items do
    cases := cases + it.casesRun
    match it.verdict with
    | .exact => ex := ex + 1
    | .auditedRefinement => ref := ref + 1
    | .sdmMismatchFound => mis := mis + 1
    | .notInSdmXml => notIn := notIn + 1
  return {
    family := name
    total := items.size
    exact := ex
    auditedRefinement := ref
    sdmMismatchFound := mis
    notInSdmXml := notIn
    totalCases := cases
  }

def renderMarkdown (scalar avx2 avx512 ext : Array ItemResult) (audits : List EdgeAudit) : String := Id.run do
  let unmapped := scalar.filter (·.isUnmappedSail)
  let sScalar := summarizeFamily "Table/Op.rows (All 345)" scalar
  let sUnmapped := summarizeFamily "Table/Op.rows (57 Sail-Unmapped)" unmapped
  let sAvx2 := summarizeFamily "IxCC.X86.Avx2 (30 ops)" avx2
  let sAvx512 := summarizeFamily "IxCC.X86.Avx2.Avx512 (32 ops)" avx512
  let sExt := summarizeFamily "IxCC.X86.Avx2.Avx512.Ext (8 NTT ops)" ext
  let allItems := scalar ++ avx2 ++ avx512 ++ ext
  let sTotal := summarizeFamily "**ALL FAMILIES COMBINED**" allItems

  let mut lines : List String := [
    "# IxCC vs. Intel SDM XML Differential Verification Report",
    "",
    "- **Intel SDM XML pin:** `https://github.com/intel/SDM` @ `35eface1b7ee003a1cda95005ec5fd83de658a64`",
    "- **Interim PDF specs (`intel/SDM#11`):** `NOP.xml`, `VZEROUPPER.xml`, `VPRORQ.xml` (MIT-licensed from `AeneasVerif/kraken` @ `0ed346cb96b11324208bfecc55392edd8e5a25c7`)",
    "- **Generated SDM forms loaded:** " ++ toString IxCCSdm.Spec.FormName.all.length,
    "",
    "## Per-Family Coverage Summary",
    "",
    "| Instruction Family | Total | `exact` | `audited_refinement` | `sdm_mismatch_found` | `not_in_sdm_xml` | Test Cases |",
    "|---|---:|---:|---:|---:|---:|---:|"
  ]
  for st in [sScalar, sUnmapped, sAvx2, sAvx512, sExt, sTotal] do
    lines := lines ++ [
      s!"| {st.family} | {st.total} | {st.exact} | {st.auditedRefinement} | {st.sdmMismatchFound} | {st.notInSdmXml} | {st.totalCases} |"
    ]

  lines := lines ++ ["", "## Targeted Architectural Edge-Case Audits", "",
    "| Audit ID | Edge Case | Verdict | IxCC Behavior | Intel SDM Behavior | Finding |",
    "|---|---|---|---|---|---|"]
  for a in audits do
    lines := lines ++ [
      s!"| `{a.id}` | {a.title} | `{a.verdict.label}` | {a.ixccBehavior} | {a.sdmBehavior} | {a.finding} |"
    ]

  -- Mismatches section
  let mismatches := allItems.filter fun it => it.verdict == .sdmMismatchFound || it.verdict == .notInSdmXml
  lines := lines ++ ["", s!"## Discrepancies & Non-Exact Findings (`sdm_mismatch_found` / `not_in_sdm_xml`: {mismatches.size})", ""]
  if mismatches.isEmpty then
    lines := lines ++ ["None."]
  else
    for it in mismatches do
      lines := lines ++ [
        s!"### [{it.family}] `{it.name}` ({it.detail}) — `{it.verdict.label}`",
        s!"- Matched SDM forms: `{", ".intercalate it.sdmFormsMatched}`"
      ]
      if !it.auditNote.isEmpty then
        lines := lines ++ [s!"- Audit note: {it.auditNote}"]
      for d in it.discrepancies do
        lines := lines ++ [
          s!"- `{d.kind}` (`{d.caseLabel}`, bytes `{d.bytesHex}`, form `{d.sdmForm}`): IxCC=`{d.ixccVal}` vs SDM=`{d.sdmVal}`"
        ]
      lines := lines ++ [""]

  -- Audited refinements summary
  let refinements := allItems.filter fun it => it.verdict == .auditedRefinement
  lines := lines ++ ["", s!"## Audited Refinements (`{refinements.size}` rows)", ""]
  for it in refinements do
    lines := lines ++ [s!"- `{it.family}` `{it.detail}` `{it.name}`: {it.auditNote}"]

  -- 57 Sail-unmapped rows detail table
  lines := lines ++ ["", s!"## 57 Sail-Unmapped Rows (`docs/ixcc-x86.md:94`) — Detailed Intel SDM Coverage", "",
    "| Row | Instruction | Verdict | Cases | Intel SDM XML Form(s) |",
    "|---|---|---|---:|---|"]
  for it in unmapped do
    lines := lines ++ [
      s!"| `{it.detail}` | `{it.name}` | `{it.verdict.label}` | {it.casesRun} | `{", ".intercalate it.sdmFormsMatched}` |"
    ]

  -- AVX2, AVX-512, Avx512.Ext tables
  for (hdr, arr) in [("AVX2 (30 Ops)", avx2), ("AVX-512 (32 Ops)", avx512), ("Avx512.Ext (8 NTT Ops)", ext)] do
    lines := lines ++ ["", s!"## {hdr} — Detailed Intel SDM Coverage", "",
      "| Op | Verdict | Cases | Intel SDM XML Form(s) |",
      "|---|---|---:|---|"]
    for it in arr do
      lines := lines ++ [
        s!"| `{it.name}` | `{it.verdict.label}` | {it.casesRun} | `{", ".intercalate it.sdmFormsMatched}` |"
      ]

  return "\n".intercalate lines ++ "\n"

end IxCCSdm.Diff

def main (args : List String) : IO UInt32 := do
  let idx := IxCCSdm.buildFormIndex
  let scalar := IxCCSdm.Diff.runScalarRows idx
  let avx2 := IxCCSdm.Diff.runAvx2Suite idx
  let avx512 := IxCCSdm.Diff.runAvx512Suite idx
  let ext := IxCCSdm.Diff.runAvx512ExtSuite idx
  let audits := IxCCSdm.Diff.runEdgeAudits idx
  let md := IxCCSdm.Diff.renderMarkdown scalar avx2 avx512 ext audits
  match args with
  | ["--report-md", path] =>
    IO.FS.writeFile path md
    IO.println s!"Wrote report to {path}"
  | [] => pure ()
  | _ =>
    IO.eprintln "usage: ixcc-sdm-diff [--report-md <path>]"
    return 2
  -- Always print concise summary to stdout
  let unmapped := scalar.filter (·.isUnmappedSail)
  for st in [
    IxCCSdm.Diff.summarizeFamily "Table/Op.rows (All 345)" scalar,
    IxCCSdm.Diff.summarizeFamily "Table/Op.rows (57 Sail-Unmapped)" unmapped,
    IxCCSdm.Diff.summarizeFamily "IxCC.X86.Avx2 (30 ops)" avx2,
    IxCCSdm.Diff.summarizeFamily "IxCC.X86.Avx2.Avx512 (32 ops)" avx512,
    IxCCSdm.Diff.summarizeFamily "IxCC.X86.Avx2.Avx512.Ext (8 NTT ops)" ext,
    IxCCSdm.Diff.summarizeFamily "TOTAL" (scalar ++ avx2 ++ avx512 ++ ext)
  ] do
    IO.println s!"{st.family}: total={st.total} exact={st.exact} refined={st.auditedRefinement} mismatch={st.sdmMismatchFound} not_in_sdm={st.notInSdmXml} cases={st.totalCases}"
  IO.println "--- Edge-Case Audits ---"
  for a in audits do
    IO.println s!"[{a.id}] ({a.verdict.label}) {a.title}: {a.finding}"
  let bad := (scalar ++ avx2 ++ avx512 ++ ext).filter fun it =>
    it.verdict == .sdmMismatchFound || it.verdict == .notInSdmXml
  if !bad.isEmpty then
    IO.println s!"--- Non-Exact Items ({bad.size}) ---"
    for it in bad do
      IO.println s!"  [{it.family}] {it.detail} {it.name} -> {it.verdict.label}"
      for d in it.discrepancies.take 3 do
        IO.println s!"    {d.kind} ({d.caseLabel}, bytes={d.bytesHex}, form={d.sdmForm}): ix={d.ixccVal} vs sdm={d.sdmVal}"
  return 0
