"""Unit tests for the translator, on hand-written ISA snippets (never text from Intel's spec).

Run from this directory: `python3 -m unittest test_translate`.
"""

from __future__ import annotations

import unittest

import isa_parse
from isa_ast import (
    Assign, Binary, BitsLit, Call, For, FunctionDecl, If, IfExpr, Index, IntLit, Let, MaskLit, Name,
    RecordUpdate, Repeat, SPlus, SRange, TBits, TName, TranslateError, VarDecl,
)
import lean_emit
import sdm_data
from isa_ast import Loc


def expr(text: str):
    (s,) = isa_parse.parse_stmts(f"let x := {text};", "test")
    assert isinstance(s, Let)
    return s.value


class LexAndLiterals(unittest.TestCase):
    def test_bits_literals_carry_their_width(self) -> None:
        self.assertEqual(expr("0x1F"), BitsLit(8, 0x1F))
        self.assertEqual(expr("0b101"), BitsLit(3, 5))

    def test_binary_literal_with_x_is_a_mask_and_only_a_pattern(self) -> None:
        (s,) = isa_parse.parse_stmts("case v of when 0b1x0 => x := 1; endcase;", "t")
        self.assertEqual(s.arms[0].patterns[0].value, MaskLit("1x0"))
        with self.assertRaises(TranslateError):
            expr("0b1x0")

    def test_integer_literal(self) -> None:
        self.assertEqual(expr("42"), IntLit(42))


class Precedence(unittest.TestCase):
    def test_multiplication_binds_tighter_than_addition(self) -> None:
        e = expr("a + b * c")
        self.assertIsInstance(e, Binary)
        self.assertEqual(e.op, "+")
        self.assertEqual(e.right.op, "*")

    def test_mixing_and_with_or_needs_parentheses(self) -> None:
        with self.assertRaises(TranslateError):
            expr("a and b or c")
        self.assertEqual(expr("(a and b) or c").op, "or")

    def test_comparisons_do_not_chain(self) -> None:
        with self.assertRaises(TranslateError):
            expr("a < b < c")

    def test_append_and_addition_do_not_mix(self) -> None:
        with self.assertRaises(TranslateError):
            expr("a ++ b + c")

    def test_if_expression_has_lowest_precedence(self) -> None:
        e = expr("if c then a + 1 else b")
        self.assertIsInstance(e, IfExpr)
        self.assertEqual(e.then.op, "+")


class Postfix(unittest.TestCase):
    def test_glued_paren_is_a_call(self) -> None:
        e = expr("F(a, n => 1)")
        self.assertIsInstance(e, Call)
        self.assertEqual([a.name for a in e.args], [None, "n"])

    def test_record_update(self) -> None:
        e = expr("F(a) with { m => 1, n => b }")
        self.assertIsInstance(e, RecordUpdate)
        self.assertIsInstance(e.base, Call)
        self.assertEqual([f for f, _ in e.fields], ["m", "n"])

    def test_slices(self) -> None:
        self.assertIsInstance(expr("x[7:0]").slices[0], SRange)
        self.assertIsInstance(expr("x[i +: 8]").slices[0], SPlus)
        self.assertIsInstance(expr("x[7:0]"), Index)


class Statements(unittest.TestCase):
    def test_if_elsif_else(self) -> None:
        (s,) = isa_parse.parse_stmts("if a then x := 1; elsif b then x := 2; else x := 3; endif;", "t")
        self.assertIsInstance(s, If)
        self.assertEqual(len(s.arms), 2)
        self.assertIsNotNone(s.else_)

    def test_for_downto(self) -> None:
        (s,) = isa_parse.parse_stmts("for i := 7 downto 0 do x[i] := 0b0; endfor;", "t")
        self.assertIsInstance(s, For)
        self.assertTrue(s.down)
        self.assertIsInstance(s.body[0], Assign)

    def test_repeat(self) -> None:
        (s,) = isa_parse.parse_stmts("repeat x := x + 1; y := x; until x == 3;", "t")
        self.assertIsInstance(s, Repeat)
        self.assertEqual(len(s.body), 2)
        self.assertIsInstance(s.cond, Binary)

    def test_unsupported_construct_is_an_error(self) -> None:
        with self.assertRaises(TranslateError):
            isa_parse.parse_stmts("while a do x := 1; endwhile;", "t")


class Declarations(unittest.TestCase):
    def test_function_with_implicit_size(self) -> None:
        (d,) = isa_parse.parse_decls(
            "function F(implicit n : {0..}, x : Bits(n)) -> Bits(n)\nbegin\n  return x;\nend", "t")
        self.assertIsInstance(d, FunctionDecl)
        self.assertTrue(d.params[0].implicit)
        self.assertIsInstance(d.params[1].type, TBits)
        self.assertEqual(lean_emit.implicit_params(d), {"n"})


class Types(unittest.TestCase):
    def test_parameterised_type_keeps_its_arguments(self) -> None:
        (s,) = isa_parse.parse_stmts("var u : T(E, 32);", "t")
        self.assertIsInstance(s, VarDecl)
        self.assertEqual(s.type, TName("T", (Name("E", s.type.args[0].loc), IntLit(32))))

    def test_parameterised_type_must_come_from_the_environment(self) -> None:
        r = lean_emit.Resolver(lean_emit.Globals(sdm_data.SpecData((), {}, ())))
        with self.assertRaises(TranslateError):
            r.type_names(TName("T", (IntLit(32),)))
        self.assertEqual(r.type_names(TName("UFloat", (IntLit(8), IntLit(32)))), {"UFloat"})
        self.assertEqual(lean_emit.type_lean(TName("UFloat", (IntLit(8), IntLit(32)))), "UFloat")


class Lowering(unittest.TestCase):
    def test_slice_forms_lower_to_low_bit_and_width(self) -> None:
        lo, w = lean_emit.slice_lo_width(expr("x[15:8]").slices[0])
        self.assertEqual((lo, w), (IntLit(8), IntLit(8)))

    def test_lean_keywords_are_quoted(self) -> None:
        self.assertEqual(lean_emit.lean_ident("end"), "«end»")
        self.assertEqual(lean_emit.lean_ident("A::B"), "A.B")

    def test_atom_parenthesises_only_when_needed(self) -> None:
        atom = lean_emit.Lowerer.atom
        self.assertEqual(atom("x"), "x")
        self.assertEqual(atom("(f x)"), "(f x)")
        self.assertEqual(atom("(← R).set_F v"), "((← R).set_F v)")
        self.assertEqual(atom("(a) + (b)"), "((a) + (b))")

    def test_topological_order_and_recursion(self) -> None:
        self.assertEqual(lean_emit.topo(["a", "b"], {"a": {"b"}, "b": set()}), ["b", "a"])
        with self.assertRaises(TranslateError):
            lean_emit.topo(["a", "b"], {"a": {"b"}, "b": {"a"}})

    def test_normalize_strips_std_prefixes_and_markers(self) -> None:
        self.assertEqual(lean_emit.normalize("Std::Bits::Zero_Extend"), "Zero_Extend")
        self.assertEqual(lean_emit.normalize("Check?"), "Check")
        self.assertIsInstance(expr("Name"), Name)


class Metadata(unittest.TestCase):
    """`check_metadata` on a hand-made form and an empty set of spec definitions."""

    def form(self, code: str, conditions: tuple[str, ...], callees: set[str], variables: set[str]):
        steps = tuple(("check", c, "#UD") for c in conditions) + (
            ("code", "execute", sdm_data.Code(code, Loc("t", 1))),)
        return sdm_data.Form("F", "t.xml", "", "V", steps, (), frozenset(callees),
                             frozenset(variables))

    def check(self, f) -> None:
        body = tuple(s for k, _, x in f.steps if k == "code" for s in isa_parse.parse_stmts(x.text, "t"))
        lean_emit.check_metadata(lean_emit.Globals(sdm_data.SpecData((), {}, ())), f, body)

    def test_names_used_by_code_or_condition_pass(self) -> None:
        self.check(self.form("AL := G(1);", ("LockPrefix",), {"G", "AL_write", "Report_Invalid_Opcode"},
                             set()))

    def test_unaccounted_callee_fails(self) -> None:
        with self.assertRaises(TranslateError):
            self.check(self.form("x := G(1);", ("LockPrefix",),
                                 {"G", "Report_Not_Available_Exception"}, set()))

    def test_unaccounted_variable_fails(self) -> None:
        with self.assertRaises(TranslateError):
            self.check(self.form("x := 1;", (), set(), {"CR0"}))


if __name__ == "__main__":
    unittest.main()
