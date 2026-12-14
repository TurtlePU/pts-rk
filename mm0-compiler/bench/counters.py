"""Diagnostic copies of the pinned checkers. Timings always use the stock binaries."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unrecognized checker source at {old!r}")
    return text.replace(old, new)


def build_counters(mm0, stock_wat, work):
    sources = sorted((mm0 / "mm0-c").glob("*.c"))
    h = hashlib.sha256()
    for path in sources:
        h.update(path.name.encode() + b"\0" + path.read_bytes())
    if h.hexdigest() != "ac2b29df63f57474facde9a9d7dd0dc282411c840819e2dc27594258179d9a97":
        raise ValueError("Expected mm0-c sources from 0d414c0bfdaaeb7fea571895127abc1fa5a3d956")
    directory = work / "counters"
    directory.mkdir()
    for path in sources:
        shutil.copyfile(path, directory / path.name)
    source = directory / "verifier.c"
    c = source.read_text()
    decl = "typedef enum { UDef, UThm, UThmEnd } unify_mode;"
    c = replace_once(c, decl, decl + r"""
static unsigned long long packets, proof_steps, theorem_steps, theorem_bytes;
static unsigned long long invocations[4], instructions[4];
static int in_unfold;
static void counts(const char *label, unsigned long long end) {
  printf("%s %llu %llu %llu %llu %llu", label, end, packets, proof_steps, theorem_steps, theorem_bytes);
  for (int i = 0; i < 4; ++i) printf(" %llu %llu", invocations[i], instructions[i]);
  putchar('\n');
}""")
    c = replace_once(c, "  g_ucmd_start = cmd;", """  const int bin = in_unfold ? 3 : mode;
  ++invocations[bin];
  g_ucmd_start = cmd;""")
    c = replace_once(c, "    g_ucmd = cmd;", "    if ((*cmd & 63) != CMD_END) ++instructions[bin];\n    g_ucmd = cmd;")
    cmd = "    g_cmd_start = cmd_start;\n    cmd_unpack_result r = cmd_unpack(cmd);"
    c = replace_once(c, cmd, cmd + """
    if ((*cmd & 63) != CMD_END) {
      ++proof_steps;
      if (IS_CMD_STMT_THM(*g_stmt)) { ++theorem_steps; theorem_bytes += r.sz; }
    }""")
    unfold = "run_unify(UDef, (u8*)&targs[p->num_args+1], e);"
    c = replace_once(c, unfold, "in_unfold = 1; " + unfold + " in_unfold = 0;")
    c = replace_once(c, "    stmt = next_stmt;\n  }", """    ++packets;
    if (stmt_type == CMD_STMT_THM) counts("public", next_stmt - file);
    stmt = next_stmt;
  }
  counts("whole", stmt - file);""")
    source.write_text(c)
    counted = directory / "mm0-count"
    with (directory / "cc.log").open("w") as log:
        cc = subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=gnu11", "main.c", "-o", counted],
                            cwd=directory, stdout=log, stderr=subprocess.STDOUT)
    if cc.returncode:
        raise RuntimeError(f"Building the MM0 counter failed. See {directory / 'cc.log'}")

    wat = replace_once(stock_wat.read_text(), "(module\n", '(module\n  (import "work" "lookup" (func $observedLookup (param i64)))\n')
    # Place globals after the stock stdin import. Wasm requires imports to come first.
    slot = '  (global $statements (mut i64) (i64.const 0))'
    wat = replace_once(wat, slot, slot + '\n' + '\n'.join(
        f'  (global ${name} (export "{name}") (mut i64) (i64.const 0))' for name in ("weakeningVisits", "substitutionVisits")))
    lookup = '  (func $lookupStatement (param $index i64) (result i64)\n'
    wat = replace_once(wat, lookup, lookup + '    (call $observedLookup (local.get $index))\n')
    for function, counter in [("matchesAfterWeakening", "weakeningVisits"), ("matchesAfterSubstitution", "substitutionVisits")]:
        start = wat.index("  (func $" + function + " ")
        body = wat.index("    (if\n", start)
        wat = wat[:body] + f'    (global.set ${counter} (i64.add (global.get ${counter}) (i64.const 1)))\n' + wat[body:]
    path = directory / "count.wat"
    path.write_text(wat)
    wasm = directory / "count.wasm"
    wat2wasm = os.environ.get("WAT2WASM", "wat2wasm")
    plain = directory / "stock.wasm"
    subprocess.run([wat2wasm, stock_wat, "-o", plain], check=True)
    if plain.read_bytes() != (stock_wat.parent / "bin/checker.wasm").read_bytes():
        raise ValueError("The Wasm source being instrumented must assemble to the measured stock binary")
    subprocess.run([wat2wasm, path, "-o", wasm], check=True)
    return counted, wasm
