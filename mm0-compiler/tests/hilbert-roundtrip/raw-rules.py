"""Transcribe the raw head symbols of the pinned, first-order Hilbert axioms."""
import hashlib
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest() == "07e6954ee3f8f046ed12ee05f64a276e6e5c9e488678e791b05e2943a5a95e0b"
text = re.sub(r"--[^\n]*", "", source.decode())
symbols, definitions, rules = {}, [], []

def template(formula, names):
    tokens = iter(re.findall(r"\w+|[()]", formula))
    def expr(token):
        if token == "(":
            t = expr(next(tokens))
            assert next(tokens) == ")"
            return t
        if token in names:
            return f"(param {names.index(token)})"
        id_, arity = symbols[token]
        args = [expr(next(tokens)) for _ in range(arity)]
        return f"(node {id_} [" + ";".join(args) + "])"
    result = expr(next(tokens))
    assert next(tokens, None) is None
    return result

for declaration in text.split(";"):
    m = re.match(r"\s*(term|def|axiom)\s+(\w+)\b(.*)", declaration, re.S)
    if not m:
        continue
    kind, name, tail = m.groups()
    names = [name for group in re.findall(r"\(([\w ]+):\s*\w+\)", tail.split("$")[0])
             for name in group.split()]
    formulas = [template(f, names) for f in re.findall(r"\$([^$]*)\$", tail)]
    if kind == "axiom":
        rules.append((name, len(names), formulas))
    else:
        id_ = len(symbols)
        if kind == "def":
            assert len(formulas) == 1
            definitions.append((id_, formulas[0]))
        symbols[name] = id_, len(names) + tail.split("$")[0].count(">")
assert (len(symbols), len(definitions), len(rules)) == (36, 16, 55)
print("""(** Generated from the pinned CombinatoryPTS-rk.mm0 by raw-rules.py.
    Physical definitions are retained for the MM0 Unfold instructions. *)
From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.MM0Compiler.Binary Require Import Raw.
Import ListNotations.
Local Open Scope N_scope.
Definition definition (id : N) : option term := match id with""")
for id_, body in definitions:
    print(f"  | {id_} => Some {body}")
print("  | _ => None end.\n\nDefinition rules : list rule := [")
print(";\n".join(f"  (* {name} *) Rule {n} ["+";".join(fs[:-1])+"] "+fs[-1] for name,n,fs in rules)+"].")
