"""Syntax tree for Intel's ISA Specification Language (the subset the translator supports)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Union


@dataclass(frozen=True)
class Loc:
    """Where a node came from: a spec source name and a 1-based line within it."""
    source: str
    line: int

    def __str__(self) -> str:
        return f"{self.source}:{self.line}"


class TranslateError(Exception):
    """Raised for any input the translator does not handle. Generation stops."""

    def __init__(self, loc: Optional[Loc], msg: str) -> None:
        super().__init__(f"{loc}: {msg}" if loc else msg)


# ---------------------------------------------------------------- types

@dataclass(frozen=True)
class TName:
    name: str
    # Arguments of a parameterised type such as `UFloat(E, N)`; only types the environment supplies
    # take them (`manifest.PARAMETERISED_TYPES`).
    args: tuple["Expr", ...] = ()


@dataclass(frozen=True)
class TBits:
    width: Expr


@dataclass(frozen=True)
class TSet:
    """An integer set type such as `{0..255}` or `{16, 32, 64}`; it is an `Integer`."""
    items: tuple[SetItem, ...]


@dataclass(frozen=True)
class TTuple:
    items: tuple[Type, ...]


@dataclass(frozen=True)
class TArray:
    size: Expr
    elem: Type


Type = Union[TName, TBits, TSet, TTuple, TArray]

# ---------------------------------------------------------------- expressions


@dataclass(frozen=True)
class IntLit:
    value: int


@dataclass(frozen=True)
class BitsLit:
    width: int
    value: int


@dataclass(frozen=True)
class MaskLit:
    """A bitmask literal such as `0b01xx`, most significant digit first."""
    digits: str


@dataclass(frozen=True)
class StrLit:
    value: str


@dataclass(frozen=True)
class Name:
    name: str
    loc: Loc


@dataclass(frozen=True)
class Unspec:
    type: Type
    loc: Loc


@dataclass(frozen=True)
class Arg:
    name: Optional[str]
    value: Expr


@dataclass(frozen=True)
class Call:
    """`F(args)` with an optional `?`/`!` marker."""
    name: str
    args: tuple[Arg, ...]
    loc: Loc


@dataclass(frozen=True)
class SBit:
    index: Expr


@dataclass(frozen=True)
class SRange:
    hi: Expr
    lo: Expr


@dataclass(frozen=True)
class SPlus:
    lo: Expr
    width: Expr


@dataclass(frozen=True)
class SMinus:
    hi: Expr
    width: Expr


@dataclass(frozen=True)
class SStar:
    index: Expr
    width: Expr


Slice = Union[SBit, SRange, SPlus, SMinus, SStar]


@dataclass(frozen=True)
class Index:
    """`base[...]`: a bit slice, an array index or a bracket-style call, decided by name resolution."""
    base: Expr
    slices: tuple[Slice, ...]
    loc: Loc


@dataclass(frozen=True)
class Field:
    base: Expr
    name: str
    loc: Loc


@dataclass(frozen=True)
class Unary:
    op: str  # 'not' or '-'
    operand: Expr
    loc: Loc


@dataclass(frozen=True)
class Binary:
    op: str
    left: Expr
    right: Expr
    loc: Loc


@dataclass(frozen=True)
class IfExpr:
    cond: Expr
    then: Expr
    else_: Expr
    loc: Loc


@dataclass(frozen=True)
class TupleExpr:
    items: tuple[Expr, ...]


@dataclass(frozen=True)
class ArrayLit:
    items: tuple[Expr, ...]


@dataclass(frozen=True)
class RecordExpr:
    type: str
    fields: tuple[tuple[str, Expr], ...]
    loc: Loc


@dataclass(frozen=True)
class RecordUpdate:
    """`base with { field => value, ... }`: a copy of a record with some fields replaced."""
    base: "Expr"
    fields: tuple[tuple[str, "Expr"], ...]
    loc: Loc


@dataclass(frozen=True)
class SetValue:
    value: Expr


@dataclass(frozen=True)
class SetRange:
    lo: Optional[Expr]
    hi: Optional[Expr]


@dataclass(frozen=True)
class SetMask:
    mask: MaskLit


SetItem = Union[SetValue, SetRange, SetMask]


@dataclass(frozen=True)
class InSet:
    value: Expr
    items: tuple[SetItem, ...]
    negated: bool
    loc: Loc


Expr = Union[IntLit, BitsLit, MaskLit, StrLit, Name, Unspec, Call, Index, Field, Unary, Binary,
             IfExpr, TupleExpr, ArrayLit, RecordExpr, InSet, RecordUpdate]

# ---------------------------------------------------------------- patterns


@dataclass(frozen=True)
class PWild:
    pass


@dataclass(frozen=True)
class PVar:
    name: str


@dataclass(frozen=True)
class PTuple:
    items: tuple[Pattern, ...]


@dataclass(frozen=True)
class PValue:
    """A literal, constant or mask pattern."""
    value: Expr


@dataclass(frozen=True)
class PSet:
    items: tuple[SetItem, ...]


Pattern = Union[PWild, PVar, PTuple, PValue, PSet]

# ---------------------------------------------------------------- statements


@dataclass(frozen=True)
class Let:
    target: Pattern
    type: Optional[Type]
    value: Expr
    mutable: bool
    loc: Loc


@dataclass(frozen=True)
class VarDecl:
    names: tuple[str, ...]
    type: Type
    loc: Loc


@dataclass(frozen=True)
class Assign:
    target: Expr  # Name, Index, Field, TupleExpr, or Name('_')
    value: Expr
    loc: Loc


@dataclass(frozen=True)
class Return:
    value: Optional[Expr]
    loc: Loc


@dataclass(frozen=True)
class Assert:
    cond: Expr
    loc: Loc


@dataclass(frozen=True)
class If:
    arms: tuple[tuple[Expr, tuple[Stmt, ...]], ...]
    else_: Optional[tuple[Stmt, ...]]
    loc: Loc


@dataclass(frozen=True)
class CaseArm:
    patterns: tuple[Pattern, ...]
    guard: Optional[Expr]
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class Case:
    discriminant: Expr
    arms: tuple[CaseArm, ...]
    otherwise: Optional[tuple[Stmt, ...]]
    loc: Loc


@dataclass(frozen=True)
class For:
    var: str
    start: Expr
    stop: Expr
    down: bool
    body: tuple[Stmt, ...]
    loc: Loc


@dataclass(frozen=True)
class Repeat:
    """`repeat body until cond;`: the body runs at least once."""
    body: tuple[Stmt, ...]
    cond: Expr
    loc: Loc


@dataclass(frozen=True)
class ProcCall:
    call: Union[Call, Index, Name]
    loc: Loc


@dataclass(frozen=True)
class Throw:
    value: Expr
    loc: Loc


Stmt = Union[Let, VarDecl, Assign, Return, Assert, If, Case, For, Repeat, ProcCall, Throw]

# ---------------------------------------------------------------- declarations


@dataclass(frozen=True)
class Param:
    name: str
    type: Type
    implicit: bool
    default: Optional[Expr]


@dataclass(frozen=True)
class FunctionDecl:
    """A function header, with a body if the definition has one.

    `setter` is true for an assignment function `F[args] := value : T`; its last parameter is the
    assigned value. `brackets` is true when declared with `[...]`.
    """
    name: str
    params: tuple[Param, ...]
    result: Optional[Type]
    setter: bool
    brackets: bool
    body: Optional[tuple[Stmt, ...]]
    loc: Loc


@dataclass(frozen=True)
class RecordDecl:
    name: str
    fields: tuple[tuple[str, Type], ...]
    loc: Loc


@dataclass(frozen=True)
class EnumDecl:
    name: str
    constants: tuple[str, ...]
    loc: Loc


@dataclass(frozen=True)
class BitfieldDecl:
    """`bitfield T = { F => [hi:lo, ...], ... } : Bits(N)`; each range is `(hi, lo)`, most significant first."""
    name: str
    fields: tuple[tuple[str, tuple[tuple[int, int], ...]], ...]
    width: int
    loc: Loc


@dataclass(frozen=True)
class TypeSynonym:
    name: str
    type: Type
    loc: Loc


@dataclass(frozen=True)
class VarDef:
    name: str
    type: Type
    loc: Loc


@dataclass(frozen=True)
class ConstDef:
    name: str
    type: Optional[Type]
    value: Expr
    loc: Loc


Decl = Union[FunctionDecl, RecordDecl, EnumDecl, BitfieldDecl, TypeSynonym, VarDef, ConstDef]
