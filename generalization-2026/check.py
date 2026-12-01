#!/usr/bin/env python3
"""
████ ПОСМОТРЕЛ — ПРОИГРАЛ ████

Ниже спрятаны состояния, которые ваша формула должна покрывать. Смысл практики —
построить обобщение руками. Поэтому нельзя читать этот код ради ответа. А запускать — можно и нужно.

    python check.py              проверить всё, что есть в answers.py
    python check.py --task t3    одну задачу
    python check.py --list       условия задач
    python check.py --report     таблица попыток (сдать вместе с answers.py)
"""
import ast, json, operator, re, sys, time
from pathlib import Path

import z3

import tasks

State = tuple[int, ...]

HIDDEN: dict[str, list[State]] = {
    "t1": [(-10, 7), (-4, 1), (-100, 50)],
    "t2": [(1, 1, 0)],
    "t3": [(4, 6), (0, 5), (2, 7), (3, 9)],
    "t4": [(10, -11), (2, -3), (100, -101), (7, -9)],
    "t5": [(99, 0, 2), (500, 10, 20), (123, 4, 0)],
    "t6": [(2, 4, 3, 3), (0, 3, 1, 1), (2, 2, 1, 0), (5, 5, 5, 4)],
    "t7": [],
    "t8": [(5, 10, 1), (1, 10, 5)],
    "t9": [(0, 4), (0, 3)],
    "t10": [(0, 0)],
}
UNSAFE_WORDS = {"UNSAFE", "НЕТ", "NO"}


class Bad(Exception):
    pass


# ----------------------------------------------------------------- разбор формулы

_CMP = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
        ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge}
_BIN = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}


def _z3(node, e):
    if isinstance(node, ast.BoolOp):
        return (z3.And if isinstance(node.op, ast.And) else z3.Or)(*[_z3(x, e) for x in node.values])
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        return z3.Not(_z3(node.operand, e))
    if isinstance(node, ast.UnaryOp) and type(node.op) in (ast.USub, ast.UAdd):
        return (-1 if isinstance(node.op, ast.USub) else 1) * _z3(node.operand, e)
    if isinstance(node, ast.Compare):
        left, parts = _z3(node.left, e), []
        for op, right in zip(node.ops, node.comparators):
            r = _z3(right, e)
            parts.append(_CMP[type(op)](left, r))
            left = r
        return parts[0] if len(parts) == 1 else z3.And(*parts)
    if isinstance(node, ast.BinOp) and type(node.op) in _BIN:
        return _BIN[type(node.op)](_z3(node.left, e), _z3(node.right, e))
    if isinstance(node, ast.Name):
        if node.id not in e:
            raise Bad(f"неизвестное имя {node.id!r}; переменные задачи: {', '.join(sorted(e))}")
        return e[node.id]
    if isinstance(node, ast.Constant) and type(node.value) in (bool, int):
        return z3.BoolVal(node.value) if isinstance(node.value, bool) else z3.IntVal(node.value)
    raise Bad("синтаксис: and/or/not, сравнения (< <= > >= == !=), + - *, константы, переменные")


def parse(text, t):
    """Строка (выражение Python) -> Z3."""
    try:
        return z3.simplify(_z3(ast.parse(text.strip(), mode="eval").body, {v[0]: var(t, v) for v in t.vars}))
    except SyntaxError as ex:
        raise Bad(f"не разбирается как выражение: {ex.msg}")


def is_lit(e):
    if z3.is_not(e):
        return is_lit(e.arg(0))
    return z3.is_bool(e) and not any(z3.is_bool(c) for c in e.children())


def cube(text, t):
    """Куб: конъюнкция литералов -> (формула, число литералов)."""
    e, lits = parse(text, t), []

    def flat(x):
        for c in (x.children() if z3.is_and(x) else [x]):
            flat(c) if z3.is_and(c) else lits.append(c)
    flat(e)
    if not all(is_lit(l) for l in lits):
        raise Bad("куб должен быть конъюнкцией литералов: сравнения и булевы переменные, соединённые `and`")
    return e, len(lits)


def leaves(e):
    if z3.is_and(e) or z3.is_or(e):
        return sum(leaves(c) for c in e.children())
    return leaves(e.arg(0)) if z3.is_not(e) else 1


# ----------------------------------------------------------------- Z3

def sat(f):
    """Модель формулы или None; unknown считаем ошибкой."""
    s = z3.Solver()
    s.set("timeout", 10000)
    r = s.check(f)
    if r == z3.unknown:
        raise Bad("Z3 не успел за 10 с — упростите формулу")
    return s.model() if r == z3.sat else None


def var(t, v, prime=False):
    n, k = v
    n += "'" if prime else ""
    return z3.Int(n) if k == "Int" else z3.Bool(n)


def prime(t, e):
    return z3.substitute(e, *[(var(t, v), var(t, v, True)) for v in t.vars])


def state_cube(t, vals: State):
    return z3.And(*[var(t, v) == (val != 0) if v[1] == "Bool" else var(t, v) == val
                    for v, val in zip(t.vars, vals)])


def model_state(t, m, prime=False) -> State:
    return tuple(int(z3.is_true(m.eval(var(t, p, prime), model_completion=True))) if p[1] == "Bool"
                 else m.eval(var(t, p, prime), model_completion=True).as_long() for p in t.vars)


def fmt(t, vals):
    return "(" + ", ".join(f"{v}={bool(val) if k == 'Bool' else val}" for (v, k), val in zip(t.vars, vals)) + ")"


# ----------------------------------------------------------------- проверки

def check_lemma(t, text):
    g, size = cube(text, t)
    for s in t.shown:
        if sat(z3.And(state_cube(t, s), g)) is None:
            return [f"СЛИШКОМ СЛАБОЕ: не покрывает показанное состояние {fmt(t, s)}"], size
    m = sat(z3.And(t.init, g))
    if m is not None:
        return [f"СЛИШКОМ СИЛЬНОЕ: в g попадает начальное состояние {fmt(t, model_state(t, m))}"], size
    m = sat(z3.And(z3.Not(g), t.trans, prime(t, g)))
    if m is not None:
        src, dst = model_state(t, m), model_state(t, m, True)
        return [f"НЕ ИНДУКТИВНО: из {fmt(t, src)} ∉ g за шаг попадаем в {fmt(t, dst)} ∈ g. "
                f"Либо включите первое в g (расширьте куб), либо исключите второе"], size
    for s in HIDDEN[t.id]:
        if sat(z3.And(state_cube(t, s), g)) is None:
            return [f"СЛИШКОМ СЛАБОЕ: не покрывает состояние {fmt(t, s)}, которое IC3 обязан "
                    f"блокировать следующим — усилите: уберите литерал или ослабьте сравнение"], size
    return [], size


def check_invariant(t, text):
    F = parse(text, t)
    if not z3.is_bool(F):
        raise Bad("F должна быть булевой формулой")
    size = leaves(F)
    m = sat(z3.And(t.init, z3.Not(F)))
    if m is not None:
        return [f"СЛИШКОМ СИЛЬНОЕ: F ложно в начальном состоянии {fmt(t, model_state(t, m))}"], size
    m = sat(z3.And(F, t.trans, z3.Not(prime(t, F))))
    if m is not None:
        return [f"НЕ ИНДУКТИВНО: {fmt(t, model_state(t, m))} ⊨ F, а наследник "
                f"{fmt(t, model_state(t, m, True))} ⊭ F. Либо исключите первое из F, либо включите второе"], size
    m = sat(z3.And(F, t.bad))
    if m is not None:
        return [f"СЛИШКОМ СЛАБОЕ: F не влечёт P — {fmt(t, model_state(t, m))} ⊨ F, но нарушает P"], size
    for s in t.shown + HIDDEN[t.id]:
        if sat(z3.And(F, state_cube(t, s))) is not None:
            return [f"СЛИШКОМ СЛАБОЕ: F не исключает CTI {fmt(t, s)}"
                    + ("" if s in t.shown else " — IC3 найдёт его следующим")], size
    return [], size


def bmc(t, depth=20, start=None):
    """Путь из start (по умолчанию Init) в Bad: (длина, [состояния]) или None."""
    def vs(i):
        return {n: (z3.Int(f"{n}__{i}") if k == "Int" else z3.Bool(f"{n}__{i}")) for n, k in t.vars}

    def ren(f, i):
        return z3.substitute(f, *[(var(t, v), vs(i)[v[0]]) for v in t.vars])

    def ren_t(i):
        return z3.substitute(t.trans, *[(var(t, v), vs(i)[v[0]]) for v in t.vars]
                             + [(var(t, v, True), vs(i + 1)[v[0]]) for v in t.vars])
    f = ren(t.init if start is None else start, 0)
    for i in range(depth + 1):
        m = sat(z3.And(f, ren(t.bad, i)))
        if m is not None:
            return i, [tuple(z3.is_true(m.eval(vs(j)[n], model_completion=True)) if k == "Bool"
                             else m.eval(vs(j)[n], model_completion=True).as_long() for n, k in t.vars)
                       for j in range(i + 1)]
        if i < depth:
            f = z3.And(f, ren_t(i))
    return None


def check(t, text):
    if text.strip().upper() in UNSAFE_WORDS:
        r = bmc(t)
        return ([], "UNSAFE: контрпример длины %d: %s" % (r[0], " → ".join(fmt(t, s) for s in r[1]))) if r \
            else (["UNSAFE не подтвердился: BMC до 20 шагов не нашёл Bad — свойство, похоже, доказуемо"], None)
    return check_lemma(t, text) if t.kind == "lemma" else check_invariant(t, text)


# ----------------------------------------------------------------- попытки и отчёт

LOG = Path(__file__).with_name("attempts.log")


def load_log():
    try:
        return json.loads(LOG.read_text(encoding="utf-8"))
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def attempt(log, tid, text):
    """Номер попытки; новая отличающаяся формула добавляется в журнал."""
    key = re.sub(r"\s+", " ", text.strip())
    lst = log.setdefault(tid, [])
    for i, ent in enumerate(lst):
        if ent["f"] == key:
            return i + 1
    lst.append({"f": key, "t": time.strftime("%Y-%m-%d %H:%M")})
    return len(lst)


def load_answers():
    try:
        from answers import ANSWERS
        return ANSWERS
    except ImportError:
        return {}


def run(t, text):
    """(ok, сообщение, размер) для одной формулы; размер — число литералов или строка (UNSAFE)."""
    try:
        probs, size = check(t, text)
        return not probs, probs[0] if probs else "OK", size
    except Bad as ex:
        return False, str(ex), None


def show_list():
    for t in tasks.TASKS:
        kind = "лемма (куб g)" if t.kind == "lemma" else "инвариант F"
        print(f"\n{t.id}  {t.title}  —  {kind}")
        print(f"  переменные: {', '.join(n for n, _ in t.vars)}")
        print(f"  программа:  {t.program}")
        print(f"  показаны:   {', '.join(fmt(t, s) for s in t.shown)}")
        print(f"  нужно:      {t.ask}")


def report(answers, log):
    print("| Задача | Формула | Попыток | Итог |\n|---|---|---:|---|")
    total = 0
    for t in tasks.TASKS:
        text = answers.get(t.id, "")
        if not text.strip():
            print(f"| {t.id} | — | — | нет ответа |\n".rstrip("\n"))
            continue
        n = attempt(log, t.id, text)
        total += n
        ok, msg, _ = run(t, text)
        print(f"| {t.id} | `{text.strip()}` | {n} | {'OK' if ok else msg.split(':')[0].strip().lower()} |")
    print(f"\nВсего попыток: {total}")


def main():
    args = sys.argv[1:]
    if "--list" in args:
        return show_list()
    answers = load_answers()
    if "--report" in args:
        return report(answers, load_log())
    only = args[args.index("--task") + 1] if "--task" in args else None
    if only and only not in tasks.BY_ID:
        sys.exit(f"нет задачи {only!r}; есть: {', '.join(tasks.BY_ID)}")
    log = load_log()
    solved = attempts = 0
    for t in tasks.TASKS:
        text = answers.get(t.id, "")
        if only and t.id != only:
            continue
        if not text.strip():
            print(f"{t.id}  {t.title}  — нет ответа")
            continue
        n = attempt(log, t.id, text)
        ok, msg, size = run(t, text)
        if not ok:
            print(f"{t.id}  {t.title}  [попытка {n}]  ✗ {msg}")
        else:
            solved, attempts = solved + 1, attempts + n
            print(f"{t.id}  {t.title}  [попытка {n}]  ✓  ({size} литерал(а/ов))" if isinstance(size, int)
                  else f"{t.id}  {t.title}  [попытка {n}]  ✓  ({size})")
            next(e for e in log[t.id] if e["f"] == re.sub(r"\s+", " ", text.strip())).setdefault("solved", n)
    LOG.write_text(json.dumps(log, ensure_ascii=False, indent=1), encoding="utf-8")
    if not only:
        print(f"\nРешено {solved}/{len(tasks.TASKS)}; попыток в решённых: {attempts}")


if __name__ == "__main__":
    main()
