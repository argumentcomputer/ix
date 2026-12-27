"""Stage T0: read the spec's XML data (instruction files and `definitions.xml.gz`)."""

from __future__ import annotations

import gzip
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from pathlib import Path

from isa_ast import Loc, TranslateError

SECTIONS = ("decode_args", "read_instr", "decode_checks", "pre_execute", "execute", "post_execute")


@dataclass(frozen=True)
class Code:
    """A block of ISA source text and where it came from."""
    text: str
    loc: Loc


@dataclass(frozen=True)
class Form:
    """One `<iform>`: an encoding of an instruction, with per-section code."""
    name: str
    file: str
    encoding: str
    valid64: str
    # The form's code in document order: ("code", section name, Code) for a section, or
    # ("check", condition, fault) for an `<exception_check>` (fault as written, e.g. "#UD").
    steps: tuple[tuple[str, str, object], ...]
    # `encoding-size` metadata as written: variable name to its legal values, e.g.
    # ("operand_size", "16/32/64"). A few forms give an expression instead of a list.
    sizes: tuple[tuple[str, str], ...]
    # The form's `<callee>` and `<var-used>` metadata: every function and global variable its code
    # uses, including the unpublished code behind its exception conditions.
    callees: frozenset[str]
    vars_used: frozenset[str]


@dataclass(frozen=True)
class Operation:
    """An `<operation>` (`Instr_<name>`): a body without header; parameters come from metadata."""
    name: str
    file: str
    inputs: tuple[tuple[str, str], ...]
    outputs: tuple[tuple[str, str], ...]
    body: Code


@dataclass(frozen=True)
class Definition:
    """A `<definition>` from `definitions.xml.gz`; `defines` lists every name it introduces."""
    name: str
    kind: str
    defines: tuple[str, ...]
    code: Code


def _code(elem: ET.Element, loc: Loc) -> Code:
    lines = [c.text or "" for c in elem.findall("code")]
    return Code("\n".join(lines), loc)


@dataclass(frozen=True)
class SpecData:
    forms: tuple[Form, ...]
    operations: dict[str, Operation]
    definitions: tuple[Definition, ...]


def load(data_dir: Path, instruction_files: list[str], extra_files: tuple[Path, ...] = ()) -> SpecData:
    """The forms and operations of `instruction_files` (in `data_dir/instruction`) and of
    `extra_files` (paths to files in the same format), with the definitions of `data_dir`."""
    forms: list[Form] = []
    operations: dict[str, Operation] = {}
    seen_forms: set[str] = set()
    paths = [data_dir / "instruction" / f for f in sorted(instruction_files)] + sorted(extra_files)
    for path in paths:
        fname = path.name
        root = ET.parse(path).getroot()
        for iform in root.iter("iform"):
            name = iform.attrib["name"]
            # The data repeats some forms verbatim (e.g. JS_RELBRb_0); keep the first.
            if name in seen_forms:
                continue
            seen_forms.add(name)
            ic = iform.find("instr_code")
            if ic is None:
                raise TranslateError(Loc(fname, 0), f"form {name} has no instr_code")
            steps: list[tuple[str, str, object]] = []
            for el in ic:
                if el.tag in SECTIONS:
                    if el.findall("code"):
                        steps.append(("code", el.tag, _code(el, Loc(f"{fname}:{name}:{el.tag}", 1))))
                elif el.tag == "exception_check":
                    steps.append(("check", el.findtext("exception_condition") or "",
                                  el.findtext("exception_fault") or ""))
                elif el.tag != "exception_checks":
                    raise TranslateError(Loc(fname, 0), f"form {name}: unexpected element {el.tag}")
            sizes = tuple((e.attrib["name"], e.attrib["size"])
                          for e in iform.findall("encoding-size"))
            forms.append(Form(name, fname, iform.attrib["encoding"], iform.attrib.get("valid64", ""),
                              tuple(steps), sizes,
                              frozenset(e.text or "" for e in iform.findall("callee")),
                              frozenset(e.text or "" for e in iform.findall("var-used"))))
        for op in root.findall("operation"):
            oname = "Instr_" + op.attrib["name"]
            ins = tuple((e.attrib["name"], e.attrib["type"]) for e in op.findall("input"))
            outs = tuple((e.attrib["name"], e.attrib["type"]) for e in op.findall("output"))
            new = Operation(oname, fname, ins, outs, _code(op, Loc(f"{fname}:{oname}", 1)))
            old = operations.get(oname)
            # Operations shared by several instructions are repeated in each file; they must agree.
            if old is not None:
                if (old.inputs, old.outputs, old.body.text) != (ins, outs, new.body.text):
                    raise TranslateError(Loc(fname, 0), f"{oname} differs from the copy in {old.file}")
                continue
            operations[oname] = new
    defs: list[Definition] = []
    with gzip.open(data_dir / "definitions.xml.gz") as f:
        root = ET.parse(f).getroot()
    for d in root.iter("definition"):
        op = d.find("operation")
        if op is None:
            continue
        name = d.attrib["name"]
        defines = tuple((e.text or "") for e in d.findall("defines"))
        defs.append(Definition(name, d.attrib["kind"], defines, _code(op, Loc(f"definitions:{name}", 1))))
    return SpecData(tuple(forms), operations, tuple(defs))
