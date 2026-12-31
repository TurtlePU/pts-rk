"""Carry class indentation across prose breaks in the pinned Literate Kotlin frontend."""
from dataclasses import replace
from pathlib import Path
import re
import sys
from textwrap import dedent, indent

from literate_kotlin.document import blocks, code_fences, parts


def class_members(source):
    """Find member listings separated from their enclosing class by prose."""
    owner = None
    for block in blocks(source):
        if block.kind == "code":
            owner = block.line - 1 if block.text.startswith("@class ") else None
        if owner is None or block.kind != "prose":
            continue
        line = block.line - 1
        for language, _, original in code_fences(block.text):
            if language is None:
                # The member header is two spaces in. Its body is one level deeper.
                for member in re.finditer(r"^  (?:def|data) [^\n]*(?:\n|\Z)(?:\n*^    [^\n]*\n?)*",
                                          original, re.MULTILINE):
                    start = line + original.count("\n", 0, member.start())
                    yield owner, start, start + len(member[0].splitlines())
            line += len(original.splitlines())


def prepare(source, *, jvm=False):
    if source.startswith("package "):
        source = "@" + source
    lines = source.splitlines(keepends=True)
    members = set()
    class_ends = {}
    for owner, start, stop in class_members(source):
        members.add(start + 1)
        class_ends[owner] = stop - 1
        # Lower each member with the frontend's ordinary declaration machinery.
        lines[start:stop] = ("@" + dedent("".join(lines[start:stop]))).splitlines(keepends=True)
    if jvm:
        for owner, end in class_ends.items():
            lines[owner] = lines[owner].rstrip("\n") + " {\n"
            lines[end] = lines[end].rstrip("\n") + "\n }\n"
    return "".join(lines), members


def paper_parts(source):
    text, members = prepare(source)
    entries = []
    for block, implementation in parts(text, paper=True):
        if block.kind == "code" and block.line in members:
            block = replace(block, text=indent(block.text.removeprefix("@"), "  "))
        entries.append((block, implementation))
    return entries


if __name__ == "__main__":
    source = Path(sys.argv[1]).read_text(encoding="utf-8")
    sys.stdout.write(prepare(source, jvm=True)[0])
