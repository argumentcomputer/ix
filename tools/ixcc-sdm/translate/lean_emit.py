"""Stages T2-T6: resolve names, compute the closure, lower to Lean `do` notation, and emit.

Typing is left to Lean's elaborator: operators are emitted as overloaded
Lean operators or type-class methods over `Bits`, `Int` and `Bool`, and the translator only decides
what each name refers to and which code has effects.
"""

from __future__ import annotations

import dataclasses
import itertools
import re
from dataclasses import dataclass, field
from typing import Iterator, Optional, Union

import manifest
from isa_ast import (
    Arg, ArrayLit, Assert, Assign, BitfieldDecl, BitsLit, Binary, Call, Case, CaseArm, ConstDef, Decl,
    EnumDecl, Expr, Field, For, FunctionDecl, If, IfExpr, Index, InSet, IntLit, Let, Loc, MaskLit,
    Name, Param, Pattern, PSet, PTuple, PValue, PVar, PWild, ProcCall, RecordDecl, RecordExpr, RecordUpdate,
    Repeat, Return, SBit, SetItem, SetMask, SetRange, SetValue, Slice, SMinus, SPlus, SRange, SStar, Stmt,
    StrLit, TArray, TBits, Throw, TName, TranslateError, TSet, TTuple, TupleExpr, Type, TypeSynonym,
    Unary, Unspec, VarDecl, VarDef,
)
import isa_parse
import sdm_data
from sdm_data import Definition, Form, Operation, SpecData

LEAN_KEYWORDS = frozenset("""
at by calc deriving do else end export fun for from have if import in instance let local match
mut namespace open partial private protected public return section show structure then theorem
unless universe variable where with class def abbrev axiom example inductive macro syntax try
catch finally break continue meta noncomputable opaque nomatch nofun termination_by decreasing_by
""".split())


def strip_marker(name: str) -> str:
    return name.rstrip("?!")


def normalize(name: str) -> str:
    """The name the manifest and definitions use for a called name."""
    name = strip_marker(name)
    for prefix in ("Std::Bits::", "Std::Integer::", "Std::Boolean::", "Std::"):
        if name.startswith(prefix):
            return name[len(prefix):]
    return name


def cond_ident(name: str) -> str:
    """The `Env.lean` function for exception condition `name`: `cond_<name>`, quoted when the name
    is not an identifier (`CPUID(ADX)`)."""
    n = f"cond_{name}"
    return n if n.replace("_", "a").isalnum() else f"«{n}»"


def lean_ident(name: str) -> str:
    name = name.replace("::", ".")
    parts = name.split(".")
    return ".".join(f"«{p}»" if p in LEAN_KEYWORDS else p for p in parts)


# ------------------------------------------------------------------ global environment


@dataclass
class Globals:
    """Every global name in the spec, parsed on demand."""
    spec: SpecData
    by_name: dict[str, Definition] = field(default_factory=dict)
    parsed: dict[str, list[Decl]] = field(default_factory=dict)

    def __post_init__(self) -> None:
        for d in self.spec.definitions:
            for n in (d.name, *d.defines):
                self.by_name.setdefault(n, d)

    def decls_of(self, name: str) -> list[Decl]:
        d = self.by_name.get(name)
        if d is None:
            return []
        if d.name not in self.parsed:
            self.parsed[d.name] = isa_parse.parse_decls(d.code.text, str(d.code.loc))
        return [x for x in self.parsed[d.name] if strip_marker(getattr(x, "name", "")) == name]

    def function(self, name: str) -> Optional[FunctionDecl]:
        for x in self.decls_of(name):
            if isinstance(x, FunctionDecl) and not x.setter:
                return x
        return None

    def setter(self, name: str) -> Optional[FunctionDecl]:
        for x in self.decls_of(name):
            if isinstance(x, FunctionDecl) and x.setter:
                return x
        return None

    def type_decl(self, name: str) -> Optional[Decl]:
        for x in self.decls_of(name):
            if isinstance(x, (RecordDecl, EnumDecl, BitfieldDecl, TypeSynonym)):
                return x
        return None

    def const(self, name: str) -> Optional[ConstDef]:
        for x in self.decls_of(name):
            if isinstance(x, ConstDef):
                return x
        return None

    def enum_of(self, const: str) -> Optional[EnumDecl]:
        d = self.by_name.get(const)
        if d is None:
            return None
        if d.name not in self.parsed:
            self.parsed[d.name] = isa_parse.parse_decls(d.code.text, str(d.code.loc))
        for x in self.parsed[d.name]:
            if isinstance(x, EnumDecl) and const in x.constants:
                return x
        return None


# ------------------------------------------------------------------ units of generated code


@dataclass
class Unit_:
    """A Lean definition to emit: a function, setter, operation, constant or form."""
    lean_name: str
    params: tuple[Param, ...]
    result: Optional[Type]
    body: tuple[Stmt, ...]
    loc: Loc
    # Names bound before the body runs (form variables), and how to bind them.
    prelude: tuple[tuple[str, str], ...] = ()
    # Appended `return` for operations with declared outputs.
    outputs: tuple[str, ...] = ()
    is_form: bool = False
    const_value: Optional[Expr] = None
    # For forms: the exception checks, as (index into `body` before which the check runs,
    # condition, exception vector).
    checks: tuple[tuple[int, str, int], ...] = ()


class Resolver:
    """Classifies names and collects everything reachable from the forms."""

    def __init__(self, g: Globals) -> None:
        self.g = g
        self.units: dict[str, Unit_] = {}  # key: spec name (setters as NAME:=)
        self.deps: dict[str, set[str]] = {}
        self.types: dict[str, Decl] = {}
        self.type_deps: dict[str, set[str]] = {}
        self.effectful: dict[str, bool] = {}
        self.todo: list[str] = []
        self.overrides_used: set[str] = set()
        self.state_used: set[str] = set()
        self.form_meta: dict[str, Form] = {}

    # -------------------------------------------------------- classification

    def lazy_defaults(self, fn: FunctionDecl) -> set[str]:
        """The parameters of `fn` whose default reads state, calls an effectful function, or is
        `UNSPECIFIED`; these are emitted as `Option` parameters (see `emit_unit`)."""
        scope = frozenset(p.name for p in fn.params)
        out = set()
        for p in fn.params:
            if p.default is None:
                continue
            for x in walk_expr(p.default):
                if isinstance(x, Unspec):
                    out.add(p.name)
                elif isinstance(x, (Name, Call)):
                    k = self.kind(x.name, scope)
                    if k in ("state", "array", "override") or (k == "func" and self.effectful.get(normalize(x.name), True)):
                        out.add(p.name)
        return out

    def kind(self, name: str, scope: frozenset[str]) -> str:
        if name in scope:
            return "local"
        if name in ("True", "False"):
            return "bool"
        n = normalize(name)
        if n in manifest.PURE:
            return "pure"
        if n in manifest.OVERRIDES:
            self.overrides_used.add(n)
            return "override"
        if name in manifest.STATE:
            self.state_used.add(name)
            return "state"
        if name in manifest.STATE_ARRAYS:
            self.state_used.add(name)
            return "array"
        if n in self.g.spec.operations:
            return "func"
        if self.g.function(n) is not None:
            return "func"
        if self.g.const(n) is not None:
            return "const"
        if self.g.enum_of(n) is not None:
            return "enum"
        return "unknown"

    def need(self, key: str) -> None:
        if key not in self.units and key not in self.todo:
            self.todo.append(key)

    def need_type(self, name: str, loc: Loc) -> None:
        if name in ("Integer", "Boolean", "Bit", "Bits") or name in self.types:
            return
        if name in HAND_WRITTEN_TYPES or name in manifest.PARAMETERISED_TYPES:
            return
        d = self.g.type_decl(name)
        if d is None:
            raise TranslateError(loc, f"unknown type {name}")
        self.types[name] = d
        deps: set[str] = set()
        if isinstance(d, RecordDecl):
            for _, t in d.fields:
                deps |= self.type_names(t)
        elif isinstance(d, TypeSynonym):
            deps |= self.type_names(d.type)
        self.type_deps[name] = deps
        for n in deps:
            self.need_type(n, loc)

    def type_names(self, t: Type) -> set[str]:
        if isinstance(t, TName):
            if t.args and t.name not in manifest.PARAMETERISED_TYPES:
                raise TranslateError(None, f"parameterised type {t.name} is not supported")
            return {t.name}
        if isinstance(t, TTuple):
            return set().union(*(self.type_names(x) for x in t.items))
        if isinstance(t, TArray):
            return self.type_names(t.elem)
        return set()

    # -------------------------------------------------------- closure

    def run(self, forms: list[Form]) -> None:
        for f in forms:
            self.add_form(f)
        for t in manifest.ROOT_TYPES:
            self.need_type(t, Loc("manifest", 0))
        for n in manifest.ROOT_FUNCTIONS:
            self.need(n)
        while self.todo:
            key = self.todo.pop()
            self.add_global(key)
        self.compute_effects()

    def add_form(self, f: Form) -> None:
        body: list[Stmt] = []
        checks: list[tuple[int, str, int]] = []
        for kind, name, x in f.steps:
            if kind == "code":
                assert isinstance(x, sdm_data.Code)
                body.extend(isa_parse.parse_stmts(x.text, str(x.loc)))
                continue
            assert isinstance(x, str)
            if name not in manifest.EXCEPTION_CONDITIONS:
                raise TranslateError(Loc(f.file, 0), f"form {f.name}: unknown exception condition {name}")
            if x not in manifest.FAULT_VECTORS:
                raise TranslateError(Loc(f.file, 0), f"form {f.name}: unknown exception fault {x}")
            checks.append((len(body), name, manifest.FAULT_VECTORS[x]))
        check_metadata(self.g, f, tuple(body))
        key = "form:" + f.name
        form_encoding(f)  # fail early on an encoding string the decoder cannot check
        self.form_meta[key] = f
        u = Unit_("Form." + lean_ident(f.name), (), None, tuple(body), Loc(f.file + ":" + f.name, 1),
                  prelude=tuple((v, f"d.{v}") for v in manifest.FORM_VARS), is_form=True,
                  checks=tuple(checks))
        self.units[key] = u
        self.deps[key] = self.scan_unit(u)

    def add_global(self, key: str) -> None:
        if key.endswith(":="):
            name = key[:-2]
            s = self.g.setter(name)
            if s is None:
                raise TranslateError(None, f"no setter for {name}")
            u = Unit_(lean_ident(name) + "_write", s.params, None, s.body or (), s.loc)
        elif key in self.g.spec.operations:
            op = self.g.spec.operations[key]
            params = tuple(Param(n, isa_parse.parse_type(t, op.file), False, None) for n, t in op.inputs)
            outs = tuple(n for n, _ in op.outputs)
            result: Optional[Type]
            if len(op.outputs) == 0:
                result = None
            elif len(op.outputs) == 1:
                result = isa_parse.parse_type(op.outputs[0][1], op.file)
            else:
                result = TTuple(tuple(isa_parse.parse_type(t, op.file) for _, t in op.outputs))
            body = isa_parse.parse_stmts(op.body.text, str(op.body.loc))
            u = Unit_(lean_ident(key), params, result, body, op.body.loc, outputs=outs)
        else:
            c = self.g.const(key)
            if c is not None:
                u = Unit_(lean_ident(key), (), c.type, (), c.loc, const_value=c.value)
            else:
                fn = self.g.function(key)
                if fn is None:
                    raise TranslateError(None, f"no definition for {key}")
                if fn.body is None:
                    raise TranslateError(fn.loc, f"{key} is published as a signature only; add it to the manifest")
                u = Unit_(lean_ident(key), fn.params, fn.result, fn.body, fn.loc)
        self.units[key] = u
        self.deps[key] = self.scan_unit(u)

    # -------------------------------------------------------- scanning (dependencies)

    def scan_unit(self, u: Unit_) -> set[str]:
        deps: set[str] = set()
        scope = set(p.name for p in u.params) | set(n for n, _ in u.prelude) | set(u.outputs)
        for p in u.params:
            for n in self.type_names(p.type):
                self.need_type(n, u.loc)
            if p.default is not None:
                self.scan_expr(p.default, frozenset(scope), deps, u.loc)
        if u.result is not None:
            for n in self.type_names(u.result):
                self.need_type(n, u.loc)
        if u.const_value is not None:
            self.scan_expr(u.const_value, frozenset(), deps, u.loc)
        self.scan_block(u.body, scope, deps)
        return deps

    def scan_block(self, body: tuple[Stmt, ...], scope: set[str], deps: set[str]) -> None:
        scope = set(scope)
        for s in body:
            self.scan_stmt(s, scope, deps)

    def bind_pattern(self, p: Pattern, scope: set[str]) -> None:
        if isinstance(p, PVar):
            scope.add(p.name)
        elif isinstance(p, PTuple):
            for x in p.items:
                self.bind_pattern(x, scope)

    def scan_stmt(self, s: Stmt, scope: set[str], deps: set[str]) -> None:
        fs = frozenset(scope)
        if isinstance(s, Let):
            self.scan_expr(s.value, fs, deps, s.loc)
            if s.type is not None:
                for n in self.type_names(s.type):
                    self.need_type(n, s.loc)
            self.bind_pattern(s.target, scope)
        elif isinstance(s, VarDecl):
            for n in self.type_names(s.type):
                self.need_type(n, s.loc)
            scope.update(s.names)
        elif isinstance(s, Assign):
            self.scan_lhs(s.target, fs, deps, s.loc)
            self.scan_expr(s.value, fs, deps, s.loc)
        elif isinstance(s, Return):
            if s.value is not None:
                self.scan_expr(s.value, fs, deps, s.loc)
        elif isinstance(s, (Assert, Throw)):
            self.scan_expr(s.cond if isinstance(s, Assert) else s.value, fs, deps, s.loc)
        elif isinstance(s, If):
            for c, b in s.arms:
                self.scan_expr(c, fs, deps, s.loc)
                self.scan_block(b, scope, deps)
            if s.else_ is not None:
                self.scan_block(s.else_, scope, deps)
        elif isinstance(s, Case):
            self.scan_expr(s.discriminant, fs, deps, s.loc)
            for arm in s.arms:
                for p in arm.patterns:
                    self.scan_pattern(p, fs, deps, s.loc)
                if arm.guard is not None:
                    self.scan_expr(arm.guard, fs, deps, s.loc)
                self.scan_block(arm.body, scope, deps)
            if s.otherwise is not None:
                self.scan_block(s.otherwise, scope, deps)
        elif isinstance(s, For):
            self.scan_expr(s.start, fs, deps, s.loc)
            self.scan_expr(s.stop, fs, deps, s.loc)
            self.scan_block(s.body, scope | {s.var}, deps)
        elif isinstance(s, Repeat):
            self.scan_block(s.body, scope, deps)
            self.scan_expr(s.cond, fs, deps, s.loc)
        elif isinstance(s, ProcCall):
            self.scan_expr(s.call, fs, deps, s.loc)
        else:
            raise TranslateError(None, f"unhandled statement {type(s).__name__}")

    def scan_pattern(self, p: Pattern, scope: frozenset[str], deps: set[str], loc: Loc) -> None:
        if isinstance(p, PValue):
            self.scan_expr(p.value, scope, deps, loc)
        elif isinstance(p, PTuple):
            for x in p.items:
                self.scan_pattern(x, scope, deps, loc)
        elif isinstance(p, PSet):
            for it in p.items:
                self.scan_set_item(it, scope, deps, loc)
        elif isinstance(p, PVar):
            raise TranslateError(loc, "binding patterns in case arms are not supported")

    def scan_set_item(self, it: SetItem, scope: frozenset[str], deps: set[str], loc: Loc) -> None:
        if isinstance(it, SetValue):
            self.scan_expr(it.value, scope, deps, loc)
        elif isinstance(it, SetRange):
            for e in (it.lo, it.hi):
                if e is not None:
                    self.scan_expr(e, scope, deps, loc)

    def scan_lhs(self, e: Expr, scope: frozenset[str], deps: set[str], loc: Loc) -> None:
        if isinstance(e, Name):
            if e.name == "_":
                return
            k = self.kind(e.name, scope)
            if k == "func":
                self.need(normalize(e.name) + ":=")
                deps.add(normalize(e.name) + ":=")
            elif k not in ("local", "state"):
                raise TranslateError(e.loc, f"cannot assign to {e.name} ({k})")
        elif isinstance(e, Index):
            k = self.kind(e.base.name, scope) if isinstance(e.base, Name) else None
            if k in ("func", "array"):
                if k == "func":
                    self.need(normalize(e.base.name) + ":=")
                    deps.add(normalize(e.base.name) + ":=")
                for sl in e.slices:
                    self.scan_slice(sl, scope, deps, loc)
                return
            self.scan_lhs(e.base, scope, deps, loc)
            self.scan_expr(e.base, scope, deps, loc)
            for sl in e.slices:
                self.scan_slice(sl, scope, deps, loc)
        elif isinstance(e, Field):
            self.scan_lhs(e.base, scope, deps, loc)
            self.scan_expr(e.base, scope, deps, loc)
        elif isinstance(e, TupleExpr):
            for x in e.items:
                self.scan_lhs(x, scope, deps, loc)
        else:
            raise TranslateError(loc, f"unsupported assignment target {type(e).__name__}")

    def scan_slice(self, sl: Slice, scope: frozenset[str], deps: set[str], loc: Loc) -> None:
        for e in slice_exprs(sl):
            self.scan_expr(e, scope, deps, loc)

    def scan_expr(self, e: Expr, scope: frozenset[str], deps: set[str], loc: Loc) -> None:
        if isinstance(e, (IntLit, BitsLit, StrLit, MaskLit)):
            return
        if isinstance(e, Name):
            k = self.kind(e.name, scope)
            if k == "unknown":
                raise TranslateError(e.loc, f"unknown name {e.name}")
            if k in ("func", "const"):
                self.need(normalize(e.name))
                deps.add(normalize(e.name))
            if k == "enum":
                en = self.g.enum_of(e.name)
                assert en is not None
                self.need_type(en.name, e.loc)
            return
        if isinstance(e, Unspec):
            for n in self.type_names(e.type):
                self.need_type(n, e.loc)
            return
        if isinstance(e, Call):
            k = self.kind(e.name, scope)
            if k == "unknown":
                raise TranslateError(e.loc, f"unknown function {e.name}")
            if k == "func":
                self.need(normalize(e.name))
                deps.add(normalize(e.name))
            elif k not in ("pure", "override"):
                raise TranslateError(e.loc, f"{e.name} is not a function ({k})")
            for a in e.args:
                self.scan_expr(a.value, scope, deps, loc)
            return
        if isinstance(e, Index):
            if isinstance(e.base, Name) and self.kind(e.base.name, scope) == "func":
                self.need(normalize(e.base.name))
                deps.add(normalize(e.base.name))
            else:
                self.scan_expr(e.base, scope, deps, loc)
            for sl in e.slices:
                self.scan_slice(sl, scope, deps, loc)
            return
        if isinstance(e, Field):
            self.scan_expr(e.base, scope, deps, loc)
            return
        if isinstance(e, Unary):
            self.scan_expr(e.operand, scope, deps, loc)
            return
        if isinstance(e, Binary):
            self.scan_expr(e.left, scope, deps, loc)
            self.scan_expr(e.right, scope, deps, loc)
            return
        if isinstance(e, IfExpr):
            for x in (e.cond, e.then, e.else_):
                self.scan_expr(x, scope, deps, loc)
            return
        if isinstance(e, TupleExpr):
            for x in e.items:
                self.scan_expr(x, scope, deps, loc)
            return
        if isinstance(e, ArrayLit):
            for x in e.items:
                self.scan_expr(x, scope, deps, loc)
            return
        if isinstance(e, RecordExpr):
            self.need_type(e.type, e.loc)
            for _, x in e.fields:
                self.scan_expr(x, scope, deps, loc)
            return
        if isinstance(e, RecordUpdate):
            self.scan_expr(e.base, scope, deps, loc)
            for _, x in e.fields:
                self.scan_expr(x, scope, deps, loc)
            return
        if isinstance(e, InSet):
            self.scan_expr(e.value, scope, deps, loc)
            for it in e.items:
                self.scan_set_item(it, scope, deps, loc)
            return
        raise TranslateError(loc, f"unhandled expression {type(e).__name__}")

    # -------------------------------------------------------- effects

    def compute_effects(self) -> None:
        """A unit is effectful (emitted in the state monad) unless it provably is not."""
        local = {k: self.locally_effectful(u) for k, u in self.units.items()}
        eff = dict(local)
        changed = True
        while changed:
            changed = False
            for k in self.units:
                if not eff[k] and any(eff.get(d, False) for d in self.deps[k]):
                    eff[k] = True
                    changed = True
        self.effectful = eff

    def locally_effectful(self, u: Unit_) -> bool:
        if u.is_form or u.lean_name.endswith("_write"):
            return True
        found = False

        def visit_expr(e: Expr, scope: frozenset[str]) -> None:
            nonlocal found
            for x in walk_expr(e):
                if isinstance(x, Unspec) or (isinstance(x, Binary) and x.op in ("/", "%")):
                    found = True
                elif isinstance(x, (Name, Call)):
                    nm = x.name
                    if nm in scope:
                        continue
                    k = self.kind(nm, scope)
                    if k in ("state", "array", "override"):
                        found = True
                elif isinstance(x, Index) and isinstance(x.base, Name):
                    if self.kind(x.base.name, scope) in ("state", "array"):
                        found = True

        scope = frozenset(p.name for p in u.params) | frozenset(u.outputs)
        for s in walk_stmts(u.body):
            if isinstance(s, (Assert, Throw)):
                found = True
            if isinstance(s, Case) and s.otherwise is None:
                found = True
            if isinstance(s, Repeat):  # can fail when out of fuel
                found = True
            if isinstance(s, Assign):
                for t in assign_roots(s.target):
                    if t not in scope and self.kind(t, frozenset()) in ("state", "array", "func"):
                        found = True
        all_scope = scope | frozenset(bound_names(u.body))
        for e in stmt_exprs(u.body):
            visit_expr(e, all_scope)
        if u.const_value is not None:
            visit_expr(u.const_value, frozenset())
        return found


# The hand-written environment defines these types (they are not published).
HAND_WRITTEN_TYPES = frozenset(["RFLAGS_Type", "CR0_Type", "CR3_Type", "CR4_Type", "IA32_EFER_Type",
                                "XCR0_Type", "MXCSR_Type", "Rounding_Mode"])


def slice_exprs(sl: Slice) -> tuple[Expr, ...]:
    if isinstance(sl, SBit):
        return (sl.index,)
    if isinstance(sl, SRange):
        return (sl.hi, sl.lo)
    if isinstance(sl, SPlus):
        return (sl.lo, sl.width)
    if isinstance(sl, SMinus):
        return (sl.hi, sl.width)
    return (sl.index, sl.width)


def walk_expr(e: Expr) -> Iterator[Expr]:
    yield e
    if isinstance(e, Call):
        for a in e.args:
            yield from walk_expr(a.value)
    elif isinstance(e, Index):
        yield from walk_expr(e.base)
        for sl in e.slices:
            for x in slice_exprs(sl):
                yield from walk_expr(x)
    elif isinstance(e, Field):
        yield from walk_expr(e.base)
    elif isinstance(e, Unary):
        yield from walk_expr(e.operand)
    elif isinstance(e, Binary):
        yield from walk_expr(e.left)
        yield from walk_expr(e.right)
    elif isinstance(e, IfExpr):
        for x in (e.cond, e.then, e.else_):
            yield from walk_expr(x)
    elif isinstance(e, TupleExpr):
        for x in e.items:
            yield from walk_expr(x)
    elif isinstance(e, ArrayLit):
        for x in e.items:
            yield from walk_expr(x)
    elif isinstance(e, RecordExpr):
        for _, x in e.fields:
            yield from walk_expr(x)
    elif isinstance(e, RecordUpdate):
        yield from walk_expr(e.base)
        for _, x in e.fields:
            yield from walk_expr(x)
    elif isinstance(e, InSet):
        yield from walk_expr(e.value)
        for it in e.items:
            if isinstance(it, SetValue):
                yield from walk_expr(it.value)
            elif isinstance(it, SetRange):
                for x in (it.lo, it.hi):
                    if x is not None:
                        yield from walk_expr(x)


def names_used(body: tuple[Stmt, ...]) -> set[str]:
    """Every function and global name the code mentions, normalised; an assignment to a global `X`
    counts as `X_write`, as the spec's metadata names it."""
    used: set[str] = {normalize(n) + "_write" for s in walk_stmts(body) if isinstance(s, Assign)
                      for n in assign_roots(s.target)}
    for e in stmt_exprs(body):
        for x in walk_expr(e):
            if isinstance(x, (Call, Name)):
                used.add(normalize(x.name))
            elif isinstance(x, Index) and isinstance(x.base, Name):
                used.add(normalize(x.base.name))
    return used


def check_metadata(g: Globals, f: Form, body: tuple[Stmt, ...]) -> None:
    """Every function and variable in a form's metadata is used by its code (including the default
    arguments of the functions it calls) or by one of its exception conditions (as
    `manifest.EXCEPTION_CONDITIONS` declares). Otherwise the form depends on unpublished code the
    translation does not account for. `Std::` names are language built-ins."""
    used = names_used(body)
    for n in list(used):
        fn = g.function(n)
        if fn is not None:
            for p in fn.params:
                if p.default is not None:
                    used |= {normalize(x.name) for x in walk_expr(p.default) if isinstance(x, Name)}
    for n in list(used):
        used |= manifest.OVERRIDE_USES.get(n, set())
    for kind, name, _ in f.steps:
        if kind == "check":
            calls, variables = manifest.EXCEPTION_CONDITIONS[name]
            used |= calls | variables
    missing = sorted(n for n in f.callees | f.vars_used
                     if not n.startswith("Std::") and normalize(n) not in used
                     and n not in ("True", "False"))
    if missing:
        raise TranslateError(Loc(f.file, 0), f"form {f.name}: metadata names unused by its code or "
                             f"exception conditions: {', '.join(missing)}")


def walk_stmts(body: tuple[Stmt, ...]) -> Iterator[Stmt]:
    for s in body:
        yield s
        if isinstance(s, If):
            for _, b in s.arms:
                yield from walk_stmts(b)
            if s.else_:
                yield from walk_stmts(s.else_)
        elif isinstance(s, Case):
            for arm in s.arms:
                yield from walk_stmts(arm.body)
            if s.otherwise:
                yield from walk_stmts(s.otherwise)
        elif isinstance(s, (For, Repeat)):
            yield from walk_stmts(s.body)


def stmt_exprs(body: tuple[Stmt, ...]) -> Iterator[Expr]:
    for s in walk_stmts(body):
        if isinstance(s, Let):
            yield s.value
        elif isinstance(s, Assign):
            yield s.target
            yield s.value
        elif isinstance(s, Return) and s.value is not None:
            yield s.value
        elif isinstance(s, Assert):
            yield s.cond
        elif isinstance(s, Throw):
            yield s.value
        elif isinstance(s, If):
            for c, _ in s.arms:
                yield c
        elif isinstance(s, Case):
            yield s.discriminant
            for arm in s.arms:
                if arm.guard is not None:
                    yield arm.guard
        elif isinstance(s, For):
            yield s.start
            yield s.stop
        elif isinstance(s, Repeat):
            yield s.cond
        elif isinstance(s, ProcCall):
            yield s.call


def bound_names(body: tuple[Stmt, ...]) -> set[str]:
    out: set[str] = set()

    def pat(p: Pattern) -> None:
        if isinstance(p, PVar):
            out.add(p.name)
        elif isinstance(p, PTuple):
            for x in p.items:
                pat(x)

    for s in walk_stmts(body):
        if isinstance(s, Let):
            pat(s.target)
        elif isinstance(s, VarDecl):
            out.update(s.names)
        elif isinstance(s, For):
            out.add(s.var)
    return out


def assign_roots(e: Expr) -> list[str]:
    if isinstance(e, Name):
        return [] if e.name == "_" else [e.name]
    if isinstance(e, (Index, Field)):
        return assign_roots(e.base)
    if isinstance(e, TupleExpr):
        return [n for x in e.items for n in assign_roots(x)]
    return []


# ------------------------------------------------------------------ lowering


def type_lean(t: Type) -> str:
    if isinstance(t, TBits):
        return "Bits"
    if isinstance(t, TSet):
        return "Int"
    if isinstance(t, TTuple):
        return "(" + " × ".join(type_lean(x) for x in t.items) + ")"
    if isinstance(t, TArray):
        return f"(Array {type_lean(t.elem)})"
    return {"Integer": "Int", "Boolean": "Bool", "Bit": "Bits"}.get(t.name, lean_ident(t.name))


def const_fold(e: Expr) -> Expr:
    """Fold integer arithmetic on literals, so that slices read as `x[0 +: 16]` rather than `15-0+1`."""
    if isinstance(e, Binary) and e.op in ("+", "-", "*"):
        a, b = const_fold(e.left), const_fold(e.right)
        if isinstance(a, IntLit) and isinstance(b, IntLit):
            return IntLit({"+": a.value + b.value, "-": a.value - b.value, "*": a.value * b.value}[e.op])
        return Binary(e.op, a, b, e.loc)
    return e


def slice_lo_width(sl: Slice) -> tuple[Expr, Expr]:
    """Every slice form as (lowest bit, width)."""
    L = Loc("slice", 0)
    one = IntLit(1)
    if isinstance(sl, SBit):
        return (sl.index, one)
    if isinstance(sl, SRange):
        return (sl.lo, const_fold(Binary("+", Binary("-", sl.hi, sl.lo, L), one, L)))
    if isinstance(sl, SPlus):
        return (sl.lo, sl.width)
    if isinstance(sl, SMinus):
        return (const_fold(Binary("+", Binary("-", sl.hi, sl.width, L), one, L)), sl.width)
    return (const_fold(Binary("*", sl.index, sl.width, L)), sl.width)


def strings_in(x: object) -> set[str]:
    """Every string in a syntax tree (dataclasses, tuples and lists), names among them."""
    if isinstance(x, str):
        return {x}
    if isinstance(x, (tuple, list)):
        return set().union(*map(strings_in, x)) if x else set()
    if dataclasses.is_dataclass(x) and not isinstance(x, type):
        return set().union(set(), *(strings_in(getattr(x, f.name)) for f in dataclasses.fields(x)))
    return set()


class Lowerer:
    """Lowers one unit's statements and expressions to Lean source lines."""

    def __init__(self, r: Resolver, unit: Unit_, monadic: bool) -> None:
        self.r = r
        self.g = r.g
        self.unit = unit
        self.monadic = monadic
        self.fresh = itertools.count()
        self.lines: list[str] = []
        self.taken = strings_in((unit.params, unit.body, unit.prelude, unit.outputs))

    def tmp(self) -> str:
        """A fresh name, skipping the unit's own names (`SHA256RNDS2` has a variable `t1`)."""
        while (name := f"t{next(self.fresh)}") in self.taken:
            pass
        return name

    def emit(self, indent: int, text: str) -> None:
        self.lines.append("  " * indent + text)

    def is_effectful_call(self, name: str, scope: frozenset[str]) -> bool:
        k = self.r.kind(name, scope)
        if k in ("state", "array", "override"):
            return True
        if k == "func":
            return self.r.effectful[normalize(name)]
        return False

    def has_effects(self, e: Expr, scope: frozenset[str]) -> bool:
        for x in walk_expr(e):
            if isinstance(x, Unspec) or (isinstance(x, Binary) and x.op in ("/", "%")):
                return True
            if isinstance(x, (Name, Call)) and self.is_effectful_call(x.name, scope):
                return True
            if isinstance(x, Index) and isinstance(x.base, Name) and self.is_effectful_call(x.base.name, scope):
                return True
        return False

    def bind(self, term: str) -> str:
        if not self.monadic:
            raise TranslateError(self.unit.loc, f"effect in pure code: {term}")
        return f"(← {term})"

    # -------------------------------------------------------- expressions

    def call_term(self, name: str, args: list[str], named: list[tuple[str, str]], scope: frozenset[str]) -> str:
        k = self.r.kind(name, scope)
        n = normalize(name)
        if k == "pure":
            head = manifest.PURE[n]
        elif k == "override":
            head = manifest.OVERRIDES[n]
        else:
            head = lean_ident(n)
        parts = [head] + [f"({a})" if " " in a and not a.startswith("(") else a for a in args]
        parts += [f"({nm} := {v})" for nm, v in named]
        term = " ".join(parts)
        if self.is_effectful_call(name, scope):
            return self.bind(term if (args or named) else head)
        return f"({term})" if (args or named) else head

    def call_args(self, fn_name: str, args: tuple[Arg, ...], scope: frozenset[str], loc: Loc) -> tuple[list[str], list[tuple[str, str]]]:
        pos: list[str] = []
        named: list[tuple[str, str]] = []
        n = normalize(fn_name)
        fn = self.g.function(n) if self.r.kind(fn_name, scope) == "func" and n not in self.g.spec.operations else None
        drop = implicit_params(fn) if fn is not None else set()
        lazy = self.r.lazy_defaults(fn) if fn is not None else set()
        lazy_pos = [p.name in lazy for p in fn.params if p.name not in drop] if fn is not None else []
        for a in args:
            v = self.expr(a.value, scope)
            if a.name is None:
                if len(pos) < len(lazy_pos) and lazy_pos[len(pos)]:
                    v = f"(some {v})" if v.startswith("(") else f"(some ({v}))"
                pos.append(v)
            elif a.name in drop:
                continue
            elif a.name in lazy:
                named.append((lean_ident(a.name), f"some {v}" if v.startswith("(") else f"some ({v})"))
            else:
                named.append((lean_ident(a.name), v))
        if fn is not None:
            expected = [p for p in fn.params if p.name not in drop]
            if len(pos) > len(expected) or any(p.default is None for p in expected[len(pos):]
                                               if p.name not in dict(named)):
                # Calls that pass implicit arguments explicitly are not supported.
                if len(pos) != len(expected):
                    raise TranslateError(loc, f"call to {n}: {len(pos)} positional arguments, expected {len(expected)}")
        return pos, named

    def expr(self, e: Expr, scope: frozenset[str]) -> str:
        e = const_fold(e)
        if isinstance(e, IntLit):
            return f"({e.value} : Int)" if e.value >= 0 else f"(({e.value}) : Int)"
        if isinstance(e, BitsLit):
            return f"(Isa.bv {e.width} {e.value:#x})"
        if isinstance(e, StrLit):
            return '"' + e.value.replace("\\", "\\\\").replace('"', '\\"') + '"'
        if isinstance(e, MaskLit):
            raise TranslateError(None, "bitmask literal outside a pattern")
        if isinstance(e, Name):
            k = self.r.kind(e.name, scope)
            if k == "local":
                return lean_ident(e.name)
            if k == "bool":
                return "true" if e.name == "True" else "false"
            if k == "state":
                return self.bind(lean_ident(e.name))
            if k == "enum":
                en = self.g.enum_of(e.name)
                assert en is not None
                return f"{lean_ident(en.name)}.{lean_ident(e.name)}"
            if k in ("func", "const", "pure", "override"):
                return self.call_term(e.name, [], [], scope)
            raise TranslateError(e.loc, f"cannot use {e.name} ({k}) as a value")
        if isinstance(e, Unspec):
            t = e.type
            if isinstance(t, TBits):
                return self.bind(f"Isa.unspec {self.expr(t.width, scope)}")
            if isinstance(t, TName) and t.name == "Bit":
                return self.bind("Isa.unspec 1")
            if isinstance(t, TName) and t.name == "Boolean":
                return self.bind("Isa.unspecBool")
            raise TranslateError(e.loc, "UNSPECIFIED of this type is not supported")
        if isinstance(e, Call):
            pos, named = self.call_args(e.name, e.args, scope, e.loc)
            return self.call_term(e.name, pos, named, scope)
        if isinstance(e, Index):
            if isinstance(e.base, Name) and self.r.kind(e.base.name, scope) in ("func", "array"):
                args = [self.expr(slice_index(sl, e.loc), scope) for sl in e.slices]
                if self.r.kind(e.base.name, scope) == "array":
                    return self.bind(lean_ident(e.base.name) + " " + " ".join(args))
                return self.call_term(e.base.name, args, [], scope)
            if isinstance(e.base, Name) and self.r.kind(e.base.name, scope) == "const":
                c = self.g.const(normalize(e.base.name))
                if c is not None and isinstance(c.type, TArray) and len(e.slices) == 1:
                    idx = self.expr(slice_index(e.slices[0], e.loc), scope)
                    return f"(({lean_ident(e.base.name)})[({idx}).toNat]!)"
            base = self.expr(e.base, scope)
            if len(e.slices) != 1:
                raise TranslateError(e.loc, "multi-part slices are not supported")
            lo, w = slice_lo_width(e.slices[0])
            return f"(Sliceable.slice {base} {self.expr(lo, scope)} {self.expr(w, scope)})"
        if isinstance(e, Field):
            return f"{self.atom(self.expr(e.base, scope))}.{lean_ident(e.name)}"
        if isinstance(e, Unary):
            v = self.expr(e.operand, scope)
            return f"(Logic.not {v})" if e.op == "not" else f"(-{v})"
        if isinstance(e, Binary):
            return self.binary(e, scope)
        if isinstance(e, IfExpr):
            c = self.expr(e.cond, scope)
            if self.has_effects(e.then, scope) or self.has_effects(e.else_, scope):
                return self.bind(f"if {c} then (do pure {self.expr(e.then, scope)}) else (do pure {self.expr(e.else_, scope)})")
            return f"(if {c} then {self.expr(e.then, scope)} else {self.expr(e.else_, scope)})"
        if isinstance(e, TupleExpr):
            return "(" + ", ".join(self.expr(x, scope) for x in e.items) + ")"
        if isinstance(e, ArrayLit):
            return "#[" + ", ".join(self.expr(x, scope) for x in e.items) + "]"
        if isinstance(e, RecordExpr):
            fields = ", ".join(f"{lean_ident(n)} := {self.expr(v, scope)}" for n, v in e.fields)
            return f"({{ {fields} }} : {lean_ident(e.type)})"
        if isinstance(e, RecordUpdate):
            fields = ", ".join(f"{lean_ident(n)} := {self.expr(v, scope)}" for n, v in e.fields)
            return f"{{ {self.expr(e.base, scope)} with {fields} }}"
        if isinstance(e, InSet):
            v = self.expr(e.value, scope)
            t = self.tmp()
            tests = [self.set_test(t, it, scope) for it in e.items]
            body = " || ".join(tests) if tests else "false"
            res = f"(let {t} := {v}; {body})"
            return f"(!{res})" if e.negated else res
        raise TranslateError(None, f"unhandled expression {type(e).__name__}")

    @staticmethod
    def atom(s: str) -> str:
        """`s`, parenthesised unless it is already a single argument."""
        if s.replace("_", "").replace(".", "").isalnum():
            return s
        if s.startswith("("):
            depth = 0
            for i, c in enumerate(s):
                depth += {"(": 1, ")": -1}.get(c, 0)
                if depth == 0:
                    if i == len(s) - 1:
                        return s
                    break
        return f"({s})"

    def set_test(self, t: str, it: SetItem, scope: frozenset[str]) -> str:
        if isinstance(it, SetValue):
            return f"IsaEq.eq {t} {self.expr(it.value, scope)}"
        if isinstance(it, SetMask):
            return f'Isa.matchMask {t} "{it.mask.digits}"'
        parts = []
        if it.lo is not None:
            parts.append(f"{self.expr(it.lo, scope)} ≤ {t}")
        if it.hi is not None:
            parts.append(f"{t} ≤ {self.expr(it.hi, scope)}")
        return f"decide ({' ∧ '.join(parts) or 'True'})"

    def binary(self, e: Binary, scope: frozenset[str]) -> str:
        a = self.expr(e.left, scope)
        if e.op in ("and then", "or else"):
            if self.has_effects(e.right, scope):
                b = self.expr(e.right, scope)
                if e.op == "and then":
                    return self.bind(f"if {a} then (do pure {b}) else pure false")
                return self.bind(f"if {a} then pure true else (do pure {b})")
            b = self.expr(e.right, scope)
            return f"({a} && {b})" if e.op == "and then" else f"({a} || {b})"
        b = self.expr(e.right, scope)
        if e.op == "==":
            return f"(IsaEq.eq {a} {b})"
        if e.op == "!=":
            return f"(!IsaEq.eq {a} {b})"
        if e.op in ("<", "<=", ">", ">="):
            op = {"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[e.op]
            return f"(decide ({a} {op} {b}))"
        if e.op in ("and", "or", "xor"):
            return f"(Logic.{e.op} {a} {b})"
        if e.op in ("+", "-", "*"):
            return f"({a} {e.op} {b})"
        if e.op in ("/", "%"):
            return self.bind(f"Isa.{'div' if e.op == '/' else 'mod'} {a} {b}")
        if e.op == "++":
            return f"({a} ++ {b})"
        if e.op == "**":
            return f"(Isa.pow {a} {b})"
        if e.op in ("<<", ">>"):
            return f"(Isa.{'shl' if e.op == '<<' else 'shr'} {a} {b})"
        raise TranslateError(e.loc, f"unhandled operator {e.op}")

    # -------------------------------------------------------- statements

    def block(self, body: tuple[Stmt, ...], scope: set[str], indent: int) -> None:
        scope = set(scope)
        start = len(self.lines)
        for s in body:
            self.stmt(s, scope, indent)
        if len(self.lines) == start:
            self.emit(indent, "pure ()")

    def pattern_binder(self, p: Pattern, scope: set[str]) -> str:
        if isinstance(p, PVar):
            scope.add(p.name)
            return lean_ident(p.name)
        if isinstance(p, PWild):
            return "_"
        if isinstance(p, PTuple):
            return "(" + ", ".join(self.pattern_binder(x, scope) for x in p.items) + ")"
        raise TranslateError(None, "refutable pattern in a declaration")

    def stmt(self, s: Stmt, scope: set[str], indent: int) -> None:
        fs = frozenset(scope)
        if isinstance(s, Let):
            v = self.expr(s.value, fs)
            mut = "mut " if s.mutable else ""
            if isinstance(s.target, PTuple) and s.mutable:
                t = self.tmp()
                self.emit(indent, f"let {t} := {v}")
                binder = self.pattern_binder(s.target, scope)
                names = [x.strip("() ") for x in binder.split(",")]
                self.emit(indent, f"let {binder} := {t}")
                for nm in names:
                    if nm != "_":
                        self.emit(indent, f"let mut {nm} := {nm}")
                return
            binder = self.pattern_binder(s.target, scope)
            ty = f" : {type_lean(s.type)}" if s.type is not None and isinstance(s.target, PVar) else ""
            self.emit(indent, f"let {mut}{binder}{ty} := {v}")
        elif isinstance(s, VarDecl):
            # A bit vector, or a value of a bitfield type, starts with its declared width, so that
            # assigning one of its slices is in range; its bits are zero, which the code overwrites
            # before reading.
            bf = self.r.types.get(s.type.name) if isinstance(s.type, TName) else None
            init = (f"Isa.Zero ({self.expr(s.type.width, fs)})" if isinstance(s.type, TBits)
                    else f"Isa.Zero ({bf.width} : Int)" if isinstance(bf, BitfieldDecl) else "default")
            for n in s.names:
                scope.add(n)
                self.emit(indent, f"let mut {lean_ident(n)} : {type_lean(s.type)} := {init}")
        elif isinstance(s, Assign):
            self.assign(s.target, s.value, scope, indent, s.loc)
        elif isinstance(s, Return):
            if s.value is None:
                self.emit(indent, "return")
            else:
                self.emit(indent, f"return {self.expr(s.value, fs)}")
        elif isinstance(s, Assert):
            self.emit(indent, f'Isa.assert {self.expr(s.cond, fs)} "{s.loc}"')
        elif isinstance(s, Throw):
            v = s.value
            if isinstance(v, RecordExpr) and v.type == "Exception_Info":
                self.emit(indent, f"Isa.raise {self.expr(v, fs)}.vector")
            else:
                raise TranslateError(s.loc, "only `throw Exception_Info{...}` is supported")
        elif isinstance(s, If):
            for i, (c, b) in enumerate(s.arms):
                kw = "if" if i == 0 else "else if"
                self.emit(indent, f"{kw} {self.expr(c, frozenset(scope))} then")
                self.block(b, scope, indent + 1)
            self.emit(indent, "else")
            if s.else_ is not None:
                self.block(s.else_, scope, indent + 1)
            else:
                self.emit(indent + 1, "pure ()")
        elif isinstance(s, Case):
            self.case(s, scope, indent)
        elif isinstance(s, For):
            if s.down:
                rng = f"(Isa.intRange {self.expr(s.stop, fs)} {self.expr(s.start, fs)}).reverse"
            else:
                rng = f"Isa.intRange {self.expr(s.start, fs)} {self.expr(s.stop, fs)}"
            self.emit(indent, f"for {lean_ident(s.var)} in {rng} do")
            self.block(s.body, scope | {s.var}, indent + 1)
        elif isinstance(s, Repeat):
            # Bounded by `Isa.repeatFuel`; running out is a model failure, which proofs rule out.
            done = self.tmp()
            self.emit(indent, f"let mut {done} := false")
            self.emit(indent, "for _ in List.range Isa.repeatFuel do")
            self.block(s.body, set(scope), indent + 1)
            self.emit(indent + 1, f"if {self.expr(s.cond, frozenset(scope | bound_names(s.body)))} then")
            self.emit(indent + 2, f"{done} := true")
            self.emit(indent + 2, "break")
            self.emit(indent, f'unless {done} do Isa.fail "{s.loc}: repeat exceeded Isa.repeatFuel iterations"')
        elif isinstance(s, ProcCall):
            c = s.call
            if isinstance(c, Call):
                pos, named = self.call_args(c.name, c.args, fs, s.loc)
                term = self.call_term(c.name, pos, named, fs)
            else:
                term = self.expr(c, fs)
            if term.startswith("(← ") and term.endswith(")"):
                term = term[3:-1]
            self.emit(indent, term)
        else:
            raise TranslateError(None, f"unhandled statement {type(s).__name__}")

    def case(self, s: Case, scope: set[str], indent: int) -> None:
        fs = frozenset(scope)
        if isinstance(s.discriminant, TupleExpr):
            ds = []
            for x in s.discriminant.items:
                t = self.tmp()
                self.emit(indent, f"let {t} := {self.expr(x, fs)}")
                ds.append(t)
        else:
            t = self.tmp()
            self.emit(indent, f"let {t} := {self.expr(s.discriminant, fs)}")
            ds = [t]
        for i, arm in enumerate(s.arms):
            tests = []
            for p in arm.patterns:
                if isinstance(p, PTuple):
                    if len(p.items) != len(ds):
                        raise TranslateError(s.loc, "tuple pattern does not match discriminant")
                    parts = [self.pattern_test(d, q, fs) for d, q in zip(ds, p.items)]
                    parts = [x for x in parts if x != "true"]
                    tests.append("(" + " && ".join(parts) + ")" if parts else "true")
                else:
                    if len(ds) != 1:
                        raise TranslateError(s.loc, "non-tuple pattern for a tuple discriminant")
                    tests.append(self.pattern_test(ds[0], p, fs))
            cond = " || ".join(tests)
            if arm.guard is not None:
                cond = f"({cond}) && {self.expr(arm.guard, fs)}"
            self.emit(indent, f"{'if' if i == 0 else 'else if'} {cond} then")
            self.block(arm.body, scope, indent + 1)
        self.emit(indent, "else")
        if s.otherwise is not None:
            self.block(s.otherwise, scope, indent + 1)
        else:
            self.emit(indent + 1, f'Isa.fail "{s.loc}: no case arm matches"')

    def pattern_test(self, d: str, p: Pattern, scope: frozenset[str]) -> str:
        if isinstance(p, PWild):
            return "true"
        if isinstance(p, PValue):
            if isinstance(p.value, MaskLit):
                return f'Isa.matchMask {d} "{p.value.digits}"'
            if isinstance(p.value, Name) and p.value.name == "_":
                return "true"
            return f"IsaEq.eq {d} {self.expr(p.value, scope)}"
        if isinstance(p, PSet):
            return "(" + " || ".join(self.set_test(d, it, scope) for it in p.items) + ")"
        raise TranslateError(None, f"unsupported pattern {type(p).__name__}")

    # -------------------------------------------------------- assignment

    def assign(self, target: Expr, value: Expr, scope: set[str], indent: int, loc: Loc) -> None:
        fs = frozenset(scope)
        if isinstance(target, TupleExpr):
            t = self.tmp()
            self.emit(indent, f"let {t} := {self.expr(value, fs)}")
            names = [self.tmp() for _ in target.items]
            self.emit(indent, f"let ({', '.join(names)}) := {t}")
            for n, x in zip(names, target.items):
                self.write(x, n, scope, indent, loc)
            return
        if isinstance(target, Name) and target.name == "_":
            self.emit(indent, f"let _ := {self.expr(value, fs)}")
            return
        self.write(target, self.expr(value, fs), scope, indent, loc)

    def write(self, target: Expr, v: str, scope: set[str], indent: int, loc: Loc) -> None:
        """Emit statements that store the Lean term `v` into the lvalue `target`."""
        fs = frozenset(scope)
        if isinstance(target, Name):
            k = self.r.kind(target.name, fs)
            if k == "local":
                self.emit(indent, f"{lean_ident(target.name)} := {v}")
            elif k == "state":
                self.emit(indent, f"{lean_ident(target.name)}_write {self.atom(v)}")
            elif k == "func":
                self.emit(indent, f"{lean_ident(normalize(target.name))}_write {self.atom(v)}")
            else:
                raise TranslateError(loc, f"cannot assign to {target.name}")
            return
        if isinstance(target, Index):
            if isinstance(target.base, Name) and self.r.kind(target.base.name, fs) in ("func", "array"):
                args = []
                for sl in target.slices:
                    t = self.tmp()
                    self.emit(indent, f"let {t} := {self.expr(slice_index(sl, loc), fs)}")
                    args.append(t)
                head = lean_ident(normalize(target.base.name))
                self.emit(indent, f"{head}_write {' '.join(args)} {self.atom(v)}")
                return
            if len(target.slices) != 1:
                raise TranslateError(loc, "multi-part slices are not supported")
            lo, w = slice_lo_width(target.slices[0])
            tl, tw = self.tmp(), self.tmp()
            self.emit(indent, f"let {tl} := {self.expr(lo, fs)}")
            self.emit(indent, f"let {tw} := {self.expr(w, fs)}")
            old = self.expr(target.base, fs)
            self.write(target.base, f"Isa.setSlice {self.atom(old)} {tl} {tw} {self.atom(v)}", scope, indent, loc)
            return
        if isinstance(target, Field):
            old = self.expr(target.base, fs)
            self.write(target.base, f"{self.atom(old)}.set_{target.name} {self.atom(v)}", scope, indent, loc)
            return
        raise TranslateError(loc, f"unsupported assignment target {type(target).__name__}")


def slice_index(sl: Slice, loc: Loc) -> Expr:
    if not isinstance(sl, SBit):
        raise TranslateError(loc, "expected an index, found a slice")
    return sl.index


def implicit_params(fn: FunctionDecl) -> set[str]:
    """Implicit size parameters; each must be the width of a later `Bits(n)` parameter."""
    out = set()
    for i, p in enumerate(fn.params):
        if p.implicit:
            if not any(isinstance(q.type, TBits) and isinstance(q.type.width, Name) and q.type.width.name == p.name
                       for q in fn.params[i + 1:]):
                raise TranslateError(fn.loc, f"implicit parameter {p.name} is not the width of a later parameter")
            out.add(p.name)
    return out


# ------------------------------------------------------------------ emission


HEADER = """{imports}

/-! Generated by `tools/ixcc-sdm/translate` from Intel's SDM XML spec. Do not edit; do not commit. -/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace IxCCSdm.Spec
"""


def emit_types(r: Resolver) -> str:
    out = [HEADER.format(imports="import IxCCSdm.Isa")]
    order = topo(list(r.types), r.type_deps)
    for name in order:
        d = r.types[name]
        out.append(f"-- {d.loc}")
        if isinstance(d, EnumDecl):
            out.append(f"inductive {lean_ident(name)} where")
            for c in d.constants:
                out.append(f"  | {lean_ident(c)}")
            out.append("  deriving DecidableEq, Inhabited, Repr")
        elif isinstance(d, RecordDecl):
            out.append(f"structure {lean_ident(name)} where")
            for f, t in d.fields:
                out.append(f"  {lean_ident(f)} : {type_lean(t)}")
            out.append("  deriving Inhabited")
            for f, t in d.fields:
                out.append(f"def {lean_ident(name)}.set_{f} (x : {lean_ident(name)}) (v : {type_lean(t)}) : "
                           f"{lean_ident(name)} := {{ x with {lean_ident(f)} := v }}")
        elif isinstance(d, BitfieldDecl):
            out.append(f"abbrev {lean_ident(name)} := Bits")
            for f, ranges in d.fields:
                parts = [f"(Sliceable.slice x {lo} {hi - lo + 1})" for hi, lo in ranges]
                out.append(f"def {lean_ident(name)}.{lean_ident(f)} (x : {lean_ident(name)}) : Bits := "
                           + " ++ ".join(parts))
                # The value's parts, most significant first, go to the ranges in order.
                total = sum(hi - lo + 1 for hi, lo in ranges)
                body = "x"
                off = total
                for hi, lo in ranges:
                    w = hi - lo + 1
                    off -= w
                    body = f"Isa.setSlice ({body}) {lo} {w} (Sliceable.slice v {off} {w})"
                out.append(f"def {lean_ident(name)}.set_{f} (x : {lean_ident(name)}) (v : Bits) : "
                           f"{lean_ident(name)} := {body}")
        elif isinstance(d, TypeSynonym):
            out.append(f"abbrev {lean_ident(name)} := {type_lean(d.type)}")
        out.append("")
    out.append("end IxCCSdm.Spec")
    return "\n".join(out) + "\n"


def emit_code(r: Resolver) -> str:
    out = [HEADER.format(imports="import IxCCSdm.Env\nimport IxCCSdm.FormSimp")]
    keys = [k for k in r.units if not k.startswith("form:")]
    order = topo(keys, {k: {d for d in r.deps[k] if not d.startswith("form:")} for k in keys})
    forms = sorted(k for k in r.units if k.startswith("form:"))
    for k in order + forms:
        out.extend(emit_unit(r, r.units[k], r.effectful[k]))
        out.append("")
    # The forms as data, so that hand-written code can name and run them.
    names = [k[len("form:"):] for k in forms]
    out.append("/-- The instruction forms in scope, by their XED iform names. -/")
    out.append("inductive FormName where")
    out.extend(f"  | {lean_ident(n)}" for n in names)
    out.append("  deriving DecidableEq, Repr, Inhabited")
    out.append("")
    out.append("/-- Complete list of all generated instruction forms. -/")
    out.append("def FormName.all : List FormName := [")
    out.extend(f"  .{lean_ident(n)}," for n in names[:-1])
    if names:
        out.append(f"  .{lean_ident(names[-1])}")
    out.append("]")
    out.append("")
    out.append("def FormName.run : FormName → Decode → M Unit")
    out.extend(f"  | .{lean_ident(n)} => Form.{lean_ident(n)}" for n in names)
    out.append("")
    out.append("/-! `FormName.run` on each form, by `rfl`. Rewrite with these: unfolding `FormName.run` with `simp`")
    out.append("builds its equation lemmas, which costs seconds per proof and grows with the form table. -/")
    out.extend(f"theorem FormName.run_{n} : FormName.run .{lean_ident(n)} = Form.{lean_ident(n)} := rfl"
               for n in names if lean_ident(n) == n)
    out.append("")
    out.append("/-- Each form's encoding string and fixed operand size, as data the decoder checks the bytes")
    out.append("against (`FormEncoding` in `Env.lean`). -/")
    out.append("def FormName.encoding : FormName → FormEncoding")
    for k, n in zip(forms, names):
        out.append(f"  | .{lean_ident(n)} => {form_encoding_lean(r.form_meta[k])}")
    out.append("")
    out.append("/-! `FormName.encoding` of each form, by `rfl`, in the simp set `form_encoding` (`FormSimp.lean`):")
    out.append("unfolding `FormName.encoding` with `simp` builds its equation lemmas, which costs seconds per proof")
    out.append("and grows with the form table. -/")
    for k, n in zip(forms, names):
        if lean_ident(n) == n:
            out.append(f"@[form_encoding] theorem FormName.encoding_{n} :")
            out.append(f"    FormName.encoding .{n} = {form_encoding_lean(r.form_meta[k])} := rfl")
    out.append("")
    out.append("end IxCCSdm.Spec")
    return "\n".join(out) + "\n"


IMM_TOKENS = frozenset(["ib", "iw", "id", "iz", "io", "cb", "cw", "cd"])
MAPS = {(): "Map_Legacy_0", (0x0F,): "Map_Legacy_1", (0x0F, 0x38): "Map_Legacy_2", (0x0F, 0x3A): "Map_Legacy_3"}


VEX_MAPS = {"0F": "Map_VEX_1", "0F38": "Map_VEX_2", "0F3A": "Map_VEX_3"}
VEX_L = {"L0": 0, "128": 0, "L1": 1, "256": 1, "LIG": None}
VEX_W = {"W0": False, "W1": True, "WIG": None}
VEX_PP = {"NP": None, "66": 0x66, "F3": 0xF3, "F2": 0xF2}


def vex_prefix(t: str, loc: Loc) -> tuple[Optional[int], str, Optional[int], Optional[bool]]:
    """A VEX encoding string's first token (`VEX.L0.F3.0F.WIG`), read as (mandatory prefix, map,
    `VEX.L`, `VEX.W`): `pp` is the mandatory prefix (`NP` for none), and `LIG`/`WIG` give `None`."""
    parts = t.split(".")
    if len(parts) != 5 or parts[0] != "VEX" or parts[1] not in VEX_L or parts[2] not in VEX_PP \
            or parts[3] not in VEX_MAPS or parts[4] not in VEX_W:
        raise TranslateError(loc, f"unsupported VEX prefix {t!r}")
    return VEX_PP[parts[2]], VEX_MAPS[parts[3]], VEX_L[parts[1]], VEX_W[parts[4]]


EVEX_MAPS = {"0F": "Map_EVEX_1", "0F38": "Map_EVEX_2", "0F3A": "Map_EVEX_3"}
EVEX_L = {"L0": 0, "128": 0, "L1": 1, "256": 1, "L2": 2, "512": 2, "LIG": None}


def evex_prefix(t: str, loc: Loc) -> tuple[Optional[int], str, Optional[int], Optional[bool]]:
    """An EVEX encoding string's first token (`EVEX.L2.66.0F.W0`), read as `vex_prefix` reads a VEX
    one; `L2`/`512` give `EVEX.L'L = 2`."""
    parts = t.split(".")
    if len(parts) != 5 or parts[0] != "EVEX" or parts[1] not in EVEX_L or parts[2] not in VEX_PP \
            or parts[3] not in EVEX_MAPS or parts[4] not in VEX_W:
        raise TranslateError(loc, f"unsupported EVEX prefix {t!r}")
    return VEX_PP[parts[2]], EVEX_MAPS[parts[3]], EVEX_L[parts[1]], VEX_W[parts[4]]


def evex_z(f: Form) -> Optional[bool]:
    """`EVEX.z` as an EVEX form fixes it, which its encoding string leaves out: `True` for a
    zeroing-masking form (`_ZERO`), `False` for a merging-masking one (`_MASK`), else `None`."""
    parts = f.name.split("_")
    if "ZERO" in parts:
        return True
    if "MASK" in parts:
        return False
    return None


DISP8N = re.compile(r"\blet disp8n := ([^;]*);")
DISP8N_BCST = re.compile(r"if context\.evex_b == 0b1 then element_size / 8 else (\d+)")
SIZE_LET = re.compile(r"\blet element_size := (\d+);")


def disp8n(f: Form, evex: bool) -> int:
    """The scale `N` of an 8-bit displacement (EVEX's compressed displacement, disp8*N) that form
    `f` passes to `Effective_Address`: the value of its `let disp8n := e`, with `EVEX.b = 0` (the
    encoder never sets `EVEX.b` on a memory form). It is 1 for legacy and VEX forms. Only the
    expressions the forms in scope use are read: a literal, `element_size / k` with `element_size`
    a literal of the form and `k` a literal (8 for one element, 2 for `vinserti64x4`'s four), and `if context.evex_b == 0b1 then element_size / 8 else N`. The value
    is used only by the encoder (`FormEncoding.disp8n`), so it is not trusted: a wrong one makes
    the encoder lemmas fail."""
    loc = Loc(f.file + ":" + f.name, 0)
    text = "\n".join(x.text for k, _, x in f.steps if k == "code")
    found = DISP8N.findall(text)
    if not found:
        return 1
    if len(found) != 1:
        raise TranslateError(loc, f"{len(found)} bindings of disp8n")
    e = found[0].strip()
    m = DISP8N_BCST.fullmatch(e)
    if e.isdigit():
        n = int(e)
    elif m is not None:
        n = int(m.group(1))
    elif (d := re.fullmatch(r"element_size / (\d+)", e)) is not None:
        sizes = SIZE_LET.findall(text)
        if len(sizes) != 1:
            raise TranslateError(loc, f"disp8n := {e!r} without a literal element_size")
        n = int(sizes[0]) // int(d.group(1))
    else:
        raise TranslateError(loc, f"unsupported disp8n expression {e!r}")
    if not evex and n != 1:
        raise TranslateError(loc, f"disp8n {n} in a form without an EVEX prefix")
    return n


def form_encoding(f: Form) -> tuple[Optional[int], str, int, bool, Union[None, str, int], bool, Optional[int],
                                    Optional[tuple[Optional[int], Optional[bool], Optional[bool]]], int]:
    """A legacy-map, VEX or EVEX form's encoding string and size metadata, read as (mandatory prefix,
    map, opcode byte, `+r`, ModRM, memory operand, fixed operand size, VEX/EVEX `L`, `W` and `z`,
    compressed-displacement scale `disp8n`). The `L`/`W`/`z` triple is `None` for a legacy form; for
    a VEX or EVEX form the mandatory prefix is the one `pp` stands for, and `z` (`evex_z`) is `None`
    for a VEX form.
    With `+r` (`b8+r`), the opcode byte's low
    three bits name a register and the opcode is the byte with them clear. ModRM is `None` if absent,
    `"r"` for `/r` and the digit for `/n`. The encoding string does not say whether `ModRM.r/m` names a register or
    memory (`ADD_GPRv_GPRv_01` and `ADD_MEMv_GPRv` are both `01 /r`); a form takes a memory operand
    when its code computes an effective address (`<callee>Effective_Address</callee>`). The operand
    size is fixed when the metadata gives a single value."""
    loc = Loc(f.file + ":" + f.name, 0)
    hexes: list[int] = []
    modrm: Union[None, str, int] = None
    plus_r = False
    vex: Optional[tuple[Optional[int], str, Optional[int], Optional[bool]]] = None
    evex = False
    for i, t in enumerate(f.encoding.split()):
        if t in IMM_TOKENS:
            pass
        elif i == 0 and t.startswith("VEX."):
            vex = vex_prefix(t, loc)
        elif i == 0 and t.startswith("EVEX."):
            vex = evex_prefix(t, loc)
            evex = True
        elif i == 0 and t == "NFx":
            # No F2 or F3 may precede the opcode (the form raises #UD on them, `REP_Not0`); a 66 may,
            # and does not change the operand size, which the form fixes. So no mandatory prefix.
            pass
        elif i == 0 and t == "NP":
            # No 66, F2 or F3 may precede the opcode. The forms raise #UD themselves on those
            # prefixes (`OSZ_Prefix`, `REP_Not0`), so the encoding needs no mandatory prefix.
            pass
        elif i == 0 and t == "NFx":
            # No F2 or F3 may precede the opcode (with one, the instruction is a `REP_` form). The
            # forms raise #UD themselves on those prefixes (`REP_Not0`), as for `NP`.
            pass
        elif modrm is None and not plus_r and len(t) == 2 and all(c in "0123456789ABCDEFabcdef" for c in t):
            hexes.append(int(t, 16))
        elif modrm is None and not plus_r and len(t) == 4 and t.endswith("+r") and int(t[:2], 16) % 8 == 0:
            hexes.append(int(t[:2], 16))
            plus_r = True
        elif modrm is None and t == "/r":
            modrm = "r"
        elif modrm is None and len(t) == 2 and t[0] == "/" and t[1] in "01234567":
            modrm = int(t[1])
        else:
            raise TranslateError(loc, f"encoding {f.encoding!r}: unsupported token {t!r}")
    prefix = None
    if vex is not None:
        if len(hexes) != 1 or plus_r:
            raise TranslateError(loc, f"encoding {f.encoding!r}: not a single VEX or EVEX opcode byte")
        prefix, mp, l, w = vex
    else:
        if len(hexes) > 1 and hexes[0] in (0x66, 0xF2, 0xF3):
            prefix, hexes = hexes[0], hexes[1:]
        if not hexes or tuple(hexes[:-1]) not in MAPS:
            raise TranslateError(loc, f"encoding {f.encoding!r}: not a legacy-map opcode")
        mp = MAPS[tuple(hexes[:-1])]
    memory = "Effective_Address" in f.callees
    if plus_r and modrm is not None:
        raise TranslateError(loc, f"encoding {f.encoding!r}: +r with a ModRM byte")
    if memory and modrm is None:
        raise TranslateError(loc, f"encoding {f.encoding!r}: a memory operand without a ModRM byte")
    osz = dict(f.sizes).get("operand_size")
    fixed = int(osz) if osz is not None and "/" not in osz else None
    vexz = None if vex is None else (l, w, evex_z(f) if evex else None)
    return prefix, mp, hexes[-1], plus_r, modrm, memory, fixed, vexz, disp8n(f, evex)


def form_encoding_lean(f: Form) -> str:
    prefix, mp, opcode, plus_r, modrm, memory, fixed, vex, n = form_encoding(f)
    m = "none" if modrm is None else ("some none" if modrm == "r" else f"some (some {modrm})")
    p = "none" if prefix is None else f"some 0x{prefix:02X}"
    o = "none" if fixed is None else f"some {fixed}"
    v = ""
    if vex is not None:
        l, w, z = vex
        ls = "none" if l is None else f"some {l}"
        ws = "none" if w is None else f"some {'true' if w else 'false'}"
        zs = "none" if z is None else f"some {'true' if z else 'false'}"
        v = f", vex := some {{ L := {ls}, W := {ws}, z := {zs} }}"
    if n != 1:
        v += f", disp8n := {n}"
    return (f"{{ mandatoryPrefix := {p}, map := .{mp}, opcode := 0x{opcode:02X}, "
            f"plusR := {'true' if plus_r else 'false'}, modrm := {m}, "
            f"memory := {'true' if memory else 'false'}, operandSize := {o}, "
            f"default64 := {'true' if f.name in manifest.DEFAULT64 else 'false'}{v} }}")


def repeats(u: Unit_) -> bool:
    """Whether form `u` writes `Repeat_String_Operation`, which must be exactly the `REP_` forms. A
    function other than a form must not write it, since only a form's own write is seen here."""
    writes = any(isinstance(s, Assign) and "Repeat_String_Operation" in assign_roots(s.target)
                 for s in walk_stmts(u.body))
    if not u.is_form:
        if writes:
            raise TranslateError(u.loc, f"{u.lean_name} writes Repeat_String_Operation, but is not a form")
        return False
    if writes != u.lean_name.startswith("Form.REP_"):
        raise TranslateError(u.loc, f"{u.lean_name}: writes Repeat_String_Operation: {writes}, but the "
                             "repeated forms are exactly the REP_ ones")
    return writes


def emit_unit(r: Resolver, u: Unit_, monadic: bool) -> list[str]:
    low = Lowerer(r, u, monadic)
    head = [f"-- {u.loc}"]
    if u.const_value is not None:
        assert u.result is not None
        head.append(f"def {u.lean_name} : {type_lean(u.result)} := {low.expr(u.const_value, frozenset())}")
        return head
    implicit: set[str] = set()
    fn_like = FunctionDecl(u.lean_name, u.params, u.result, False, False, None, u.loc)
    if not u.is_form:
        implicit = implicit_params(fn_like)
    params = []
    lazy = r.lazy_defaults(fn_like) if not u.is_form else set()
    for p in u.params:
        if p.name in implicit:
            continue
        ty = type_lean(p.type)
        if p.name in lazy:
            # A default that reads state or is UNSPECIFIED: Lean evaluates defaults outside the
            # monad, so the parameter is optional and the default is computed in the body.
            params.append(f"({lean_ident(p.name)} : Option {ty} := none)")
        elif p.default is not None:
            params.append(f"({lean_ident(p.name)} : {ty} := {low.expr(p.default, frozenset(q.name for q in u.params))})")
        else:
            params.append(f"({lean_ident(p.name)} : {ty})")
    if u.is_form:
        params = ["(d : Decode)"]
    res = type_lean(u.result) if u.result is not None else "Unit"
    ret = f"M {res}" if monadic else res
    sig = " ".join([f"def {u.lean_name}"] + params + [f": {ret} :="])
    if repeats(u):
        # A `rep` string form sets `Repeat_String_Operation` while iterations remain, and the spec's
        # `Step` then runs the instruction again with `RIP` unchanged: `repeatForm` in `Env.lean`, via
        # `repeatFormErrata`.
        # The pointer registers (RSI 6, RDI 7) feed the zero-count errata override (`TRUST.md`,
        # "Errata overrides").
        if "MOVS" in u.lean_name:
            ptrs = "[6, 7]"
        elif "STOS" in u.lean_name:
            ptrs = "[7]"
        else:
            raise TranslateError(u.loc, f"{u.lean_name}: pointer registers for the rep errata override unknown")
        head.append(sig + f" repeatFormErrata d.address_size {ptrs} do")
    else:
        head.append(sig + (" do" if monadic else " Id.run do"))
    scope: set[str] = set(p.name for p in u.params) | set(u.outputs)
    for p in u.params:
        if p.name in implicit:
            q = next(q for q in u.params if isinstance(q.type, TBits) and isinstance(q.type.width, Name)
                     and q.type.width.name == p.name)
            low.emit(1, f"let {lean_ident(p.name)} : Int := {lean_ident(q.name)}.w")
    for p in u.params:
        if p.name in lazy:
            d = low.expr(p.default, frozenset(q.name for q in u.params))
            x = lean_ident(p.name)
            low.emit(1, f"let {x} : {type_lean(p.type)} ← match {x} with")
            low.emit(2, "| some v => pure v")
            low.emit(2, f"| none => {d[3:-1] if d.startswith('(← ') and d.endswith(')') else 'pure ' + d}")
    for n, src in u.prelude:
        scope.add(n)
        low.emit(1, f"let {lean_ident(n)} := {src}")
    assigned = {n for s in walk_stmts(u.body) if isinstance(s, Assign) for n in assign_roots(s.target)}
    for p in u.params:
        if p.name in assigned:
            low.emit(1, f"let mut {lean_ident(p.name)} := {lean_ident(p.name)}")
    if u.is_form:
        # Exception checks run at their place in the form, between sections.
        checks = list(u.checks)
        for i, s in enumerate(u.body):
            while checks and checks[0][0] == i:
                _, c, vec = checks.pop(0)
                low.emit(1, f"if (← {cond_ident(c)} context) then Isa.raise {vec}")
            low.stmt(s, scope, 1)
        for _, c, vec in checks:
            low.emit(1, f"if (← {cond_ident(c)} context) then Isa.raise {vec}")
        if not u.body and not u.checks:
            low.emit(1, "pure ()")
    else:
        low.block(u.body, scope, 1)
    if u.outputs:
        rv = ", ".join(lean_ident(o) for o in u.outputs)
        low.emit(1, f"return {'(' + rv + ')' if len(u.outputs) > 1 else rv}")
    return head + low.lines


def topo(keys: list[str], deps: dict[str, set[str]]) -> list[str]:
    out: list[str] = []
    state: dict[str, int] = {}

    def visit(k: str, path: list[str]) -> None:
        if state.get(k) == 2:
            return
        if state.get(k) == 1:
            raise TranslateError(None, "recursive definitions: " + " -> ".join(path + [k]))
        state[k] = 1
        for d in sorted(deps.get(k, ())):
            if d in deps:
                visit(d, path + [k])
        state[k] = 2
        out.append(k)

    for k in sorted(keys):
        visit(k, [])
    return out
