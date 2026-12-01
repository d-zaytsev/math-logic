"""
Формулы пишутся в answers.py, проверяются в check.py.

  lemma      написать куб g (конъюнкцию литералов), который содержит показанные состояния
             и в который нельзя попасть (Init ∉ g, из состояния вне g за шаг в g не войти).
             Тогда ¬g — индуктивная лемма, исключающая все эти состояния.
  invariant  написать F: Init ⇒ F, F ∧ T ⇒ F′, F ⇒ P, F исключает все CTI.
"""
from dataclasses import dataclass

import z3
from z3 import And, Bool, Int, Not, Or


@dataclass
class Task:
    id: str
    kind: str                         # "lemma" | "invariant"
    title: str
    program: str
    vars: list[tuple[str, str]]       # [(имя, "Int" | "Bool")]
    init: z3.BoolRef
    trans: z3.BoolRef                 # формула над v и v'
    bad: z3.BoolRef                   # формула над v; для инварианта — это ¬P
    shown: list[tuple[int, ...]]      # показанные состояния (для Bool — 0/1)
    ask: str = ""


def _ints(names):
    return [Int(n) for n in names], [Int(n + "'") for n in names]


def _bools(names):
    return [Bool(n) for n in names], [Bool(n + "'") for n in names]


def _cube(vs, bits):
    return And(*[x if b else Not(x) for x, b in zip(vs, bits)])


def _table(v, vp, rows: dict[tuple[int, ...], tuple[int, ...]]):
    return Or(*[And(_cube(v, s), _cube(vp, t)) for s, t in rows.items()])


# t1. Инвариант. x=1; y=1; x'=x+1; y'=y+x; P: y>0.
def t1():
    (x, y), (xp, yp) = _ints("xy")
    return Task("t1", "invariant", "Усиление P",
                "x = 1; y = 1; while (*) { x = x + 1; y = y + x }; assert(y > 0)",
                [("x", "Int"), ("y", "Int")], And(x == 1, y == 1), And(xp == x + 1, yp == y + x), y <= 0,
                [(-1, 1), (-2, 1), (-3, 2)],
                "напишите F: Init ⇒ F, F ∧ T ⇒ F′, F ⇒ (y > 0), F исключает все CTI")


# t2. Лемма. Булева система: 000→101, 001→011, 010→101, 011→011, 100→101, 101→111, 110→101, 111→011.
def t2():
    v, vp = _bools(["v1", "v2", "v3"])
    rows = {(0, 0, 0): (1, 0, 1), (0, 0, 1): (0, 1, 1), (0, 1, 0): (1, 0, 1), (0, 1, 1): (0, 1, 1),
            (1, 0, 0): (1, 0, 1), (1, 0, 1): (1, 1, 1), (1, 1, 0): (1, 0, 1), (1, 1, 1): (0, 1, 1)}
    return Task("t2", "lemma", "Булева система (три бита)",
                "Init: v1=0, v2=0, v3=1; T — таблица в tasks.py; Bad: v1 ∧ v3",
                [("v1", "Bool"), ("v2", "Bool"), ("v3", "Bool")],
                And(Not(v[0]), Not(v[1]), v[2]), _table(v, vp, rows), And(v[0], v[2]),
                [(0, 0, 0), (0, 1, 0), (1, 0, 0)],
                "напишите куб g над {v1, v2, v3}, который содержит показанные состояния")


# t3. Лемма. a=b=0; a++; b++; Bad: a<=5 ∧ b>5.
def t3():
    (a, b), (ap, bp) = _ints("ab")
    return Task("t3", "lemma", "два счётчика",
                "a = 0; b = 0; while (*) { a++; b++ }; assert(!(a <= 5 && b > 5))",
                [("a", "Int"), ("b", "Int")], And(a == 0, b == 0), And(ap == a + 1, bp == b + 1),
                And(a <= 5, b > 5), [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
                "напишите куб g над {a, b}, который содержит показанные состояния")


# t4. Инвариант. a=b=0; a := a+b; b++; P: a>=0.
def t4():
    (a, b), (ap, bp) = _ints("ab")
    return Task("t4", "invariant", "a := a + b",
                "a = 0; b = 0; while (*) { a = a + b; b++ }; assert(a >= 0)",
                [("a", "Int"), ("b", "Int")], And(a == 0, b == 0), And(ap == a + b, bp == b + 1), a < 0,
                [(0, -1), (1, -2), (5, -7), (3, -4), (0, -5)],
                "напишите F: Init ⇒ F, F ∧ T ⇒ F′, F ⇒ (a >= 0), F исключает все CTI")


# t5. Лемма. a=b=c=0; все три ++; Bad: a>=100 ∧ b≠c.
def t5():
    (a, b, c), (ap, bp, cp) = _ints("abc")
    return Task("t5", "lemma", "три счётчика, порог 100",
                "a = b = c = 0; while (*) { a++; b++; c++ }; assert(a < 100 || b == c)",
                [("a", "Int"), ("b", "Int"), ("c", "Int")], And(a == 0, b == 0, c == 0),
                And(ap == a + 1, bp == b + 1, cp == c + 1), And(a >= 100, b != c),
                [(99, 0, 1), (99, 7, 3), (150, 2, 5), (99, 1, 0)],
                "напишите куб g над {a, b, c}, который содержит показанные состояния")


# t6. Лемма. a=b=c=d=0; либо (a++, b++), либо (c++, d++); Bad: a<=c ∧ b>d.
def t6():
    (a, b, c, d), (ap, bp, cp, dp) = _ints("abcd")
    return Task("t6", "lemma", "две пары счётчиков",
                "a = b = c = d = 0; while (*) { if (*) { a++; b++ } else { c++; d++ } }; assert(!(a <= c && b > d))",
                [("a", "Int"), ("b", "Int"), ("c", "Int"), ("d", "Int")], And(a == 0, b == 0, c == 0, d == 0),
                Or(And(ap == a + 1, bp == b + 1, cp == c, dp == d), And(ap == a, bp == b, cp == c + 1, dp == d + 1)),
                And(a <= c, b > d), [(1, 2, 2, 2), (0, 2, 1, 1), (1, 1, 1, 0)],
                "напишите куб g над {a, b, c, d}, который содержит показанные состояния")


# t7. Лемма. Как t3, но b += 2.
def t7():
    (a, b), (ap, bp) = _ints("ab")
    return Task("t7", "lemma", "Как t3 но b += 2",
                "a = 0; b = 0; while (*) { a++; b += 2 }; assert(!(a <= 5 && b > 5))",
                [("a", "Int"), ("b", "Int")], And(a == 0, b == 0), And(ap == a + 1, bp == b + 2),
                And(a <= 5, b > 5), [(1, 2), (2, 4), (3, 6), (4, 8)],
                "напишите куб g над {a, b}, который содержит показанные состояния")


# t8. Лемма. a=b=c=0; b++ всегда, a++ или c++ (значит b = a + c); Bad: a<=5 ∧ c<=5 ∧ b>10.
def t8():
    (a, b, c), (ap, bp, cp) = _ints("abc")
    return Task("t8", "lemma", "b считает всё",
                "a = 0; b = 0; c = 0; while (*) { b++; if (*) a++ else c++ }; assert(!(a <= 5 && c <= 5 && b > 10))",
                [("a", "Int"), ("b", "Int"), ("c", "Int")], And(a == 0, b == 0, c == 0),
                Or(And(bp == b + 1, ap == a + 1, cp == c), And(bp == b + 1, ap == a, cp == c + 1)),
                And(a <= 5, c <= 5, b > 10), [(0, 10, 0), (2, 10, 3), (4, 10, 4)],
                "напишите куб g над {a, b, c}, который содержит показанные состояния")


# t9. Лемма. a=b=0; a++ пока a<5 (потолок), b++ всегда; Bad: a<=4 ∧ b>4. «b > a» ломается о потолок.
def t9():
    (a, b), (ap, bp) = _ints("ab")
    return Task("t9", "lemma", "счётчик с потолком",
                "a = 0; b = 0; while (*) { if (a < 5) a++; b++ }; assert(a >= 5 or b <= 4)",
                [("a", "Int"), ("b", "Int")], And(a == 0, b == 0),
                Or(And(a < 5, ap == a + 1, bp == b + 1), And(a >= 5, ap == a, bp == b + 1)),
                And(a <= 4, b > 4), [(1, 4), (2, 4), (3, 4)],
                "напишите куб g над {a, b}, который содержит показанные состояния")


# t10. Инвариант. x=0, up; x идёт до 10 и обратно.
def t10():
    (x,), (xp,) = _ints("x")
    (up,), (upp,) = _bools(["up"])
    return Task("t10", "invariant", "туда-сюда",
                "x = 0; up = True; while (*) { if up: x++; up = (x < 10) else: x--; up = (x == 0) }; assert(0 <= x <= 10)",
                [("x", "Int"), ("up", "Bool")], And(x == 0, up),
                Or(And(up, xp == x + 1, upp == (xp < 10)), And(Not(up), xp == x - 1, upp == (xp == 0))),
                Or(x < 0, x > 10), [(10, 1)],
                "напишите F: Init ⇒ F, F ∧ T ⇒ F′, F ⇒ (0 <= x <= 10), F исключает все CTI")


TASKS = [t1(), t2(), t3(), t4(), t5(), t6(), t7(), t8(), t9(), t10()]
BY_ID = {t.id: t for t in TASKS}
