from pathlib import Path
import re
import sys

directory = Path("theories/ExplicitPTS/research")
source, work = (Path(arg) / directory for arg in sys.argv[1:])
if source.resolve() == work.resolve():
    raise ValueError("use a separate build copy")
files = {f.stem: f.read_text() for f in source.glob("*.v")}
alias = re.compile(r"\bModule\s+(\w+)\s*:=\s*([\w.]+)\.")
imports = re.compile(
    r"From PTSrk.ExplicitPTS.research Require Import ([\w\s]+)\."
)
qualified_name = re.compile(r"\b\w+(?:\.\w+)+")
aliases = {name: dict(alias.findall(s)) for name, s in files.items()}


def resolve(name, scope):
    parts = name.split(".")
    if parts[0] in scope:
        parts[0] = resolve(scope[parts[0]], scope)
    while len(parts) > 1 and parts[1] in aliases.get(parts[0], {}):
        module = aliases[parts[0]]
        parts[:2] = [resolve(module[parts[1]], module)]
    return ".".join(parts)


for name, text in files.items():
    scope = {}
    for group in imports.findall(text):
        for module_name in group.split():
            for key, value in aliases[module_name].items():
                scope[key] = resolve(value, aliases[module_name])
    for group in re.findall(r"^Import ([\w. ]+)\.", text, re.MULTILINE):
        for path in group.split():
            module_name = resolve(path, scope)
            for key, value in aliases.get(module_name, {}).items():
                scope[key] = resolve(value, aliases[module_name])
    for key, value in alias.findall(text):
        scope[key] = resolve(value, scope)
    result = qualified_name.sub(
        lambda m: resolve(m[0], scope), alias.sub("", text)
    )
    dest = work / (name + ".v")
    if not dest.exists() or dest.read_text() != result:
        dest.write_text(result)
