"""Lexer and parser for Intel's ISA Specification Language.

The grammar follows the language reference (`ISA_LRM.docbook` in the spec data). The reference does
not define operator precedence, so the parser only accepts expressions whose meaning does not depend
on it: operators from different groups below must be parenthesised when mixed, except for the
conventional tighter binding of arithmetic over comparison over logical operators.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Callable, Optional

from isa_ast import (
    Arg, ArrayLit, Assert, Assign, BitfieldDecl, BitsLit, Binary, Call, Case, CaseArm, ConstDef, Decl,
    EnumDecl, Expr, Field, For, FunctionDecl, If, IfExpr, Index, InSet, IntLit, Let, Loc, MaskLit,
    Name, Param, Pattern, PSet, PTuple, PValue, PVar, PWild, ProcCall, RecordDecl, RecordExpr, RecordUpdate,
    Repeat, Return, SBit, SetItem, SetMask, SetRange, SetValue, Slice, SMinus, SPlus, SRange, SStar, Stmt,
    StrLit, TArray, TBits, Throw, TName, TranslateError, TSet, TTuple, TupleExpr, Type, TypeSynonym,
    Unary, Unspec, VarDecl, VarDef,
)

KEYWORDS = frozenset("""
and array as assert begin bitfield case catch do downto else elsif end endcase endfor endif endtry
endwhile enumeration exception export for foreign function if implicit import let not of optimize
or others record repeat return then throw to try type until use var when where while with xor
UNSPECIFIED otherwise pure
""".split())

SYMBOLS = sorted("""
:= == != <= >= << >> ** ++ +: -: *: => -> .. + - * / % < > ( ) [ ] { } , ; : . ? ! =
""".split(), key=len, reverse=True)


@dataclass(frozen=True)
class Tok:
    kind: str  # 'id', 'kw', 'int', 'bits', 'mask', 'str', 'sym', 'eof'
    text: str
    line: int
    # True when no whitespace separates this token from the previous one.
    glued: bool


_TOKEN_RE = re.compile(r"""
    (?P<ws>[ \t\r\n]+)
  | (?P<comment>//[^\n]*)
  | (?P<hex>0x[0-9A-Fa-f_]+)
  | (?P<bin>0b[01xX_]+)
  | (?P<int>[0-9][0-9_]*)
  | (?P<id>[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*)
  | (?P<str>"[^"\n]*")
""", re.VERBOSE)


def lex(text: str, source: str, first_line: int = 1) -> list[Tok]:
    toks: list[Tok] = []
    pos = 0
    line = first_line
    glued = False
    if "'''" in text:
        raise TranslateError(Loc(source, first_line), "fenced blocks are not supported")
    while pos < len(text):
        m = _TOKEN_RE.match(text, pos)
        if m:
            kind = m.lastgroup
            s = m.group()
            assert kind is not None
            if kind in ("ws", "comment"):
                line += s.count("\n")
                pos = m.end()
                glued = False
                continue
            if kind == "hex":
                digits = s[2:].replace("_", "")
                toks.append(Tok("bits", f"{4 * len(digits)}:{int(digits, 16)}", line, glued))
            elif kind == "bin":
                digits = s[2:].replace("_", "").lower()
                if "x" in digits:
                    toks.append(Tok("mask", digits, line, glued))
                else:
                    toks.append(Tok("bits", f"{len(digits)}:{int(digits, 2)}", line, glued))
            elif kind == "int":
                toks.append(Tok("int", s.replace("_", ""), line, glued))
            elif kind == "id":
                toks.append(Tok("kw" if s in KEYWORDS else "id", s, line, glued))
            else:
                toks.append(Tok("str", s[1:-1], line, glued))
            pos = m.end()
            glued = True
            continue
        for sym in SYMBOLS:
            if text.startswith(sym, pos):
                toks.append(Tok("sym", sym, line, glued))
                pos += len(sym)
                glued = True
                break
        else:
            raise TranslateError(Loc(source, line), f"unexpected character {text[pos]!r}")
    toks.append(Tok("eof", "", line, False))
    return toks


# Binary operator groups, loosest first. Operators in one group may be chained freely with each
# other (left-associative) except where noted; mixing groups at the same level needs parentheses.
_LOGICAL = ("and", "or", "xor", "and then", "or else")
_COMPARE = ("==", "!=", "<", "<=", ">", ">=")
_CONCAT = ("++",)
_ADD = ("+", "-")
_MUL = ("*", "/", "%")
_SHIFT = ("<<", ">>")
_POW = ("**",)


class Parser:
    def __init__(self, toks: list[Tok], source: str) -> None:
        self.toks = toks
        self.i = 0
        self.source = source

    # ------------------------------------------------------------ token helpers

    def peek(self, k: int = 0) -> Tok:
        return self.toks[min(self.i + k, len(self.toks) - 1)]

    def loc(self) -> Loc:
        return Loc(self.source, self.peek().line)

    def error(self, msg: str) -> TranslateError:
        t = self.peek()
        return TranslateError(self.loc(), f"{msg} (at {t.text or t.kind!r})")

    def at(self, text: str) -> bool:
        t = self.peek()
        return t.kind in ("sym", "kw") and t.text == text

    def at_kw_seq(self, *words: str) -> bool:
        return all(self.peek(k).kind == "kw" and self.peek(k).text == w for k, w in enumerate(words))

    def take(self, text: str) -> bool:
        if self.at(text):
            self.i += 1
            return True
        return False

    def expect(self, text: str) -> None:
        if not self.take(text):
            raise self.error(f"expected {text!r}")

    def ident(self) -> str:
        t = self.peek()
        if t.kind != "id":
            raise self.error("expected identifier")
        self.i += 1
        return t.text

    def sep_list(self, item: Callable[[], object], close: str) -> list:  # type: ignore[type-arg]
        out = []
        if self.take(close):
            return out
        while True:
            out.append(item())
            if self.take(close):
                return out
            self.expect(",")

    # ------------------------------------------------------------ types

    def type_(self) -> Type:
        if self.take("{"):
            return TSet(tuple(self.sep_list(self.set_item, "}")))
        if self.take("("):
            return TTuple(tuple(self.sep_list(self.type_, ")")))
        if self.take("array"):
            self.expect("[")
            size = self.expr()
            self.expect("]")
            self.expect("of")
            return TArray(size, self.type_())
        name = self.ident()
        if name == "Bits":
            self.expect("(")
            width = self.expr()
            self.expect(")")
            return TBits(width)
        if self.take("("):
            return TName(name, tuple(self.sep_list(self.expr, ")")))
        return TName(name)

    def set_item(self) -> SetItem:
        if self.peek().kind == "mask":
            return SetMask(MaskLit(self.toks[self._advance()].text))
        if self.take(".."):
            if self.at("}") or self.at(","):
                return SetRange(None, None)
            return SetRange(None, self.expr_no_compare())
        lo = self.expr_no_compare()
        if self.take(".."):
            if self.at("}") or self.at(","):
                return SetRange(lo, None)
            return SetRange(lo, self.expr_no_compare())
        return SetValue(lo)

    def _advance(self) -> int:
        self.i += 1
        return self.i - 1

    # ------------------------------------------------------------ expressions

    def expr(self) -> Expr:
        if self.at("if"):
            return self.if_expr()
        return self.logical()

    def if_expr(self) -> Expr:
        loc = self.loc()
        if not self.take("elsif"):
            self.expect("if")
        cond = self.expr()
        self.expect("then")
        then = self.expr()
        if self.at("elsif"):
            # `if a then x elsif b then y else z` is `if a then x else (if b then y else z)`
            return IfExpr(cond, then, self.if_expr(), loc)
        self.expect("else")
        return IfExpr(cond, then, self.expr(), loc)

    def _logical_op(self) -> Optional[str]:
        if self.at_kw_seq("and", "then"):
            return "and then"
        if self.at_kw_seq("or", "else"):
            return "or else"
        t = self.peek()
        if t.kind == "kw" and t.text in ("and", "or", "xor"):
            return t.text
        return None

    def logical(self) -> Expr:
        left = self.compare()
        op = self._logical_op()
        if op is None:
            return left
        while True:
            cur = self._logical_op()
            if cur is None:
                return left
            if cur != op:
                raise self.error(f"mixing {op!r} and {cur!r} needs parentheses")
            loc = self.loc()
            self.i += len(cur.split())
            left = Binary(op, left, self.compare(), loc)

    def compare(self) -> Expr:
        left = self.expr_no_compare()
        loc = self.loc()
        # `in` is not a keyword in the reference, so it lexes as an identifier.
        if self.at("not") and self.peek(1).kind == "id" and self.peek(1).text == "in":
            self.i += 2
            return InSet(left, self.in_rhs(), True, loc)
        if self.peek().kind == "id" and self.peek().text == "in":
            self.i += 1
            return InSet(left, self.in_rhs(), False, loc)
        t = self.peek()
        if t.kind == "sym" and t.text in _COMPARE:
            self.i += 1
            right = self.expr_no_compare()
            nt = self.peek()
            if nt.kind == "sym" and nt.text in _COMPARE:
                raise self.error("chained comparisons are not supported")
            return Binary(t.text, left, right, loc)
        return left

    def in_rhs(self) -> tuple[SetItem, ...]:
        if self.peek().kind == "mask":
            return (SetMask(MaskLit(self.toks[self._advance()].text)),)
        self.expect("{")
        return tuple(self.sep_list(self.set_item, "}"))

    def expr_no_compare(self) -> Expr:
        return self.level(0)

    _LEVELS: tuple[tuple[tuple[str, ...], ...], ...] = (
        (_CONCAT, _ADD),   # level 0: '++' and '+'/'-' must not be mixed
        (_MUL, _SHIFT),    # level 1
        (_POW,),           # level 2
    )

    def level(self, n: int) -> Expr:
        if n == len(self._LEVELS):
            return self.unary()
        left = self.level(n + 1)
        group: Optional[tuple[str, ...]] = None
        while True:
            t = self.peek()
            if t.kind != "sym":
                return left
            g = next((g for g in self._LEVELS[n] if t.text in g), None)
            if g is None:
                return left
            if group is not None and g is not group:
                raise self.error(f"mixing {group[0]!r} and {t.text!r} needs parentheses")
            group = g
            loc = self.loc()
            self.i += 1
            right = self.level(n + 1)
            if t.text == "**":
                # right-associative, and only allowed once without parentheses
                if self.at("**"):
                    raise self.error("chained '**' needs parentheses")
            left = Binary(t.text, left, right, loc)

    def unary(self) -> Expr:
        loc = self.loc()
        if self.take("not"):
            return Unary("not", self.unary(), loc)
        # `!` for `not`, as in the string forms' `Repeat_String_Operation := !Is_Zero(...)`.
        if self.peek().kind == "sym" and self.peek().text == "!":
            self.i += 1
            return Unary("not", self.unary(), loc)
        if self.at("-"):
            self.i += 1
            return Unary("-", self.unary(), loc)
        return self.postfix(self.primary())

    def primary(self) -> Expr:
        t = self.peek()
        loc = self.loc()
        if t.kind == "int":
            self.i += 1
            return IntLit(int(t.text))
        if t.kind == "bits":
            self.i += 1
            w, v = t.text.split(":")
            return BitsLit(int(w), int(v))
        if t.kind == "mask":
            raise self.error("bitmask literal outside a pattern")
        if t.kind == "str":
            self.i += 1
            return StrLit(t.text)
        if self.take("UNSPECIFIED"):
            self.expect(":")
            return Unspec(self.type_(), loc)
        if self.take("array"):
            self.expect("(")
            return ArrayLit(tuple(self.sep_list(self.expr, ")")))
        if self.take("("):
            first = self.expr()
            if self.take(")"):
                return first
            items = [first]
            while self.take(","):
                items.append(self.expr())
            self.expect(")")
            return TupleExpr(tuple(items))
        if self.at("if"):
            raise self.error("if-expression must be parenthesised here")
        if t.kind == "id":
            self.i += 1
            name = t.text
            nxt = self.peek()
            if nxt.kind == "sym" and nxt.text in ("?", "!") and nxt.glued and self.peek(1).text == "(":
                self.i += 1
                name = name + nxt.text
                nxt = self.peek()
            if nxt.kind == "sym" and nxt.text == "(" and nxt.glued:
                self.i += 1
                args = self.sep_list(self.arg, ")")
                return Call(name, tuple(args), loc)
            if nxt.kind == "sym" and nxt.text == "{" and name[:1].isupper() and self._looks_like_record():
                self.i += 1
                fields = self.sep_list(self.record_field, "}")
                return RecordExpr(name, tuple(fields), loc)
            if name.endswith(("?", "!")):
                raise self.error("exception marker without call")
            return Name(name, loc)
        raise self.error("expected expression")

    def _looks_like_record(self) -> bool:
        return self.peek(1).kind == "id" and self.peek(2).text == "=>"

    def record_field(self) -> tuple[str, Expr]:
        name = self.ident()
        self.expect("=>")
        return (name, self.expr())

    def arg(self) -> Arg:
        if self.peek().kind == "id" and self.peek(1).text == "=>":
            name = self.ident()
            self.expect("=>")
            return Arg(name, self.expr())
        return Arg(None, self.expr())

    def postfix(self, e: Expr) -> Expr:
        while True:
            loc = self.loc()
            if self.at("[") and self.peek().glued:
                self.i += 1
                slices = self.sep_list(self.slice, "]")
                e = Index(e, tuple(slices), loc)
            elif self.at(".") and self.peek(1).kind == "id":
                self.i += 1
                e = Field(e, self.ident(), loc)
            elif self.at("with") and self.peek(1).text == "{":
                self.i += 2
                e = RecordUpdate(e, tuple(self.sep_list(self.record_field, "}")), loc)
            else:
                return e

    def slice(self) -> Slice:
        a = self.expr()
        if self.take(":"):
            return SRange(a, self.expr())
        if self.take("+:"):
            return SPlus(a, self.expr())
        if self.take("-:"):
            return SMinus(a, self.expr())
        if self.take("*:"):
            return SStar(a, self.expr())
        return SBit(a)

    # ------------------------------------------------------------ patterns

    def pattern(self) -> Pattern:
        t = self.peek()
        if self.take("("):
            return PTuple(tuple(self.sep_list(self.pattern, ")")))
        if t.kind == "id" and t.text == "_":
            self.i += 1
            return PWild()
        if t.kind == "mask":
            self.i += 1
            return PValue(MaskLit(t.text))
        if self.take("{"):
            return PSet(tuple(self.sep_list(self.set_item, "}")))
        return PValue(self.expr_no_compare())

    def binder(self) -> Pattern:
        """An irrefutable pattern in a declaration."""
        if self.take("("):
            return PTuple(tuple(self.sep_list(self.binder, ")")))
        name = self.ident()
        return PWild() if name == "_" else PVar(name)

    # ------------------------------------------------------------ statements

    def block(self, *enders: str) -> tuple[Stmt, ...]:
        """Statements up to one of `enders`, or to the end of input if there are none."""
        out: list[Stmt] = []
        while not any(self.at(e) for e in enders):
            if self.peek().kind == "eof":
                if enders:
                    raise self.error(f"expected one of {enders}")
                break
            out.append(self.stmt())
        return tuple(out)

    def stmt(self) -> Stmt:
        loc = self.loc()
        if self.at("let") or self.at("var"):
            mutable = self.at("var")
            self.i += 1
            if mutable and self.peek().kind == "id" and self.peek(1).text in (",", ":") and not self._decl_has_init():
                names = [self.ident()]
                while self.take(","):
                    names.append(self.ident())
                self.expect(":")
                ty = self.type_()
                self.expect(";")
                return VarDecl(tuple(names), ty, loc)
            target = self.binder()
            ty = self.type_() if self.take(":") else None
            self.expect(":=")
            value = self.expr()
            self.expect(";")
            return Let(target, ty, value, mutable, loc)
        if self.take("return"):
            if self.take(";"):
                return Return(None, loc)
            value = self.expr()
            self.expect(";")
            return Return(value, loc)
        if self.take("assert"):
            cond = self.expr()
            self.expect(";")
            return Assert(cond, loc)
        if self.take("throw"):
            value = self.expr()
            self.expect(";")
            return Throw(value, loc)
        if self.take("if"):
            arms = []
            cond = self.expr()
            self.expect("then")
            arms.append((cond, self.block("elsif", "else", "endif")))
            else_ = None
            while True:
                if self.take("elsif"):
                    cond = self.expr()
                    self.expect("then")
                    arms.append((cond, self.block("elsif", "else", "endif")))
                elif self.take("else"):
                    else_ = self.block("endif")
                else:
                    break
            self.expect("endif")
            self.expect(";")
            return If(tuple(arms), else_, loc)
        if self.take("case"):
            disc = self.expr()
            self.expect("of")
            arms_c = []
            otherwise = None
            while self.take("when"):
                pats = [self.pattern()]
                while self.take(","):
                    pats.append(self.pattern())
                guard = None
                if self.take("if"):
                    guard = self.expr()
                self.expect("=>")
                arms_c.append(CaseArm(tuple(pats), guard, self.block("when", "otherwise", "endcase")))
            if self.take("otherwise"):
                self.expect("=>")
                otherwise = self.block("endcase")
            self.expect("endcase")
            self.expect(";")
            return Case(disc, tuple(arms_c), otherwise, loc)
        if self.take("for"):
            var = self.ident()
            self.expect(":=")
            start = self.expr()
            if self.take("to"):
                down = False
            elif self.take("downto"):
                down = True
            else:
                raise self.error("expected 'to' or 'downto'")
            stop = self.expr()
            self.expect("do")
            # The string forms close a loop with `end` (REP_MOVSB_0 and the like), elsewhere `endfor`.
            body = self.block("endfor", "end")
            if not self.take("end"):
                self.expect("endfor")
            self.expect(";")
            return For(var, start, stop, down, body, loc)
        if self.take("repeat"):
            body = self.block("until")
            self.expect("until")
            cond = self.expr()
            self.expect(";")
            return Repeat(body, cond, loc)
        t = self.peek()
        if t.kind == "kw":
            raise self.error(f"unsupported statement {t.text!r}")
        lhs = self.lhs()
        if self.take(":="):
            value = self.expr()
            self.expect(";")
            return Assign(lhs, value, loc)
        self.expect(";")
        if not isinstance(lhs, (Call, Index, Name)):
            raise TranslateError(loc, "expected a procedure call")
        return ProcCall(lhs, loc)

    def _decl_has_init(self) -> bool:
        k = 0
        depth = 0
        while True:
            t = self.peek(k)
            if t.kind == "eof" or (t.text == ";" and depth == 0):
                return False
            if t.text == ":=" and depth == 0:
                return True
            if t.text in ("(", "[", "{"):
                depth += 1
            if t.text in (")", "]", "}"):
                depth -= 1
            k += 1

    def lhs(self) -> Expr:
        if self.take("("):
            items = self.sep_list(self.lhs, ")")
            return TupleExpr(tuple(items))
        return self.postfix(self.primary())

    # ------------------------------------------------------------ declarations

    def decls(self) -> list[Decl]:
        out: list[Decl] = []
        while self.peek().kind != "eof":
            out.append(self.decl())
        return out

    def decl(self) -> Decl:
        loc = self.loc()
        self.take("pure")
        if self.take("function"):
            return self.function(loc)
        if self.take("var"):
            name = self.ident()
            self.expect(":")
            ty = self.type_()
            self.expect(";")
            return VarDef(name, ty, loc)
        if self.take("let"):
            name = self.ident()
            ty = self.type_() if self.take(":") else None
            self.expect(":=")
            value = self.expr()
            self.expect(";")
            return ConstDef(name, ty, value, loc)
        if self.take("enumeration"):
            name = self.ident()
            self.expect("=")
            self.expect("{")
            consts = self.sep_list(self.ident, "}")
            self.expect(";")
            return EnumDecl(name, tuple(consts), loc)
        if self.take("record") or self.take("exception"):
            name = self.ident()
            self.expect("=")
            self.expect("{")
            fields = self.sep_list(self.record_decl_field, "}")
            self.expect(";")
            return RecordDecl(name, tuple(fields), loc)
        if self.take("bitfield"):
            name = self.ident()
            self.expect("=")
            self.expect("{")
            bfields = self.sep_list(self.bitfield_field, "}")
            self.expect(":")
            ty = self.type_()
            if not (isinstance(ty, TBits) and isinstance(ty.width, IntLit)):
                raise TranslateError(loc, "bitfield base must be Bits(N) with literal N")
            self.expect(";")
            return BitfieldDecl(name, tuple(bfields), ty.width.value, loc)
        if self.take("type"):
            name = self.ident()
            self.expect("=")
            ty = self.type_()
            self.expect(";")
            return TypeSynonym(name, ty, loc)
        raise self.error("expected declaration")

    def record_decl_field(self) -> tuple[str, Type]:
        name = self.ident()
        self.expect(":")
        ty = self.type_()
        if self.at(":="):
            raise self.error("record field defaults are not supported")
        return (name, ty)

    def bitfield_field(self) -> tuple[str, tuple[tuple[int, int], ...]]:
        name = self.ident()
        self.expect("=>")
        self.expect("[")
        ranges = self.sep_list(self.bit_range, "]")
        return (name, tuple(ranges))

    def bit_range(self) -> tuple[int, int]:
        hi = self.peek()
        if hi.kind != "int":
            raise self.error("expected bit index")
        self.i += 1
        if self.take(":"):
            lo = self.peek()
            if lo.kind != "int":
                raise self.error("expected bit index")
            self.i += 1
            return (int(hi.text), int(lo.text))
        return (int(hi.text), int(hi.text))

    def function(self, loc: Loc) -> FunctionDecl:
        name = self.ident()
        if self.peek().kind == "sym" and self.peek().text in ("?", "!"):
            name += self.peek().text
            self.i += 1
        params: list[Param] = []
        brackets = False
        if self.take("("):
            params = self.sep_list(self.param, ")")
        elif self.take("["):
            brackets = True
            params = self.sep_list(self.param, "]")
        setter = False
        result: Optional[Type] = None
        if self.take("->"):
            result = self.type_()
        elif self.take(":="):
            setter = True
            vname = self.ident()
            self.expect(":")
            params.append(Param(vname, self.type_(), False, None))
        body: Optional[tuple[Stmt, ...]] = None
        if self.take("begin"):
            body = self.block("end")
            self.expect("end")
        else:
            self.take(";")
        return FunctionDecl(name, tuple(params), result, setter, brackets, body, loc)

    def param(self) -> Param:
        implicit = self.take("implicit")
        name = self.ident()
        self.expect(":")
        ty = self.type_()
        default = self.expr() if self.take(":=") else None
        return Param(name, ty, implicit, default)


def parse_stmts(text: str, source: str, first_line: int = 1) -> tuple[Stmt, ...]:
    return Parser(lex(text, source, first_line), source).block()


def parse_decls(text: str, source: str, first_line: int = 1) -> list[Decl]:
    return Parser(lex(text, source, first_line), source).decls()


def parse_type(text: str, source: str) -> Type:
    p = Parser(lex(text, source), source)
    ty = p.type_()
    if p.peek().kind != "eof":
        raise p.error("trailing input after type")
    return ty
