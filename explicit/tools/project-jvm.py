"""Project constructor enums, companion readers and named entry points to JVM Kotlin."""
from pathlib import Path
import re
import sys

from literate_kotlin.document import parts
from literate_kotlin.records import record_headers


def entry_point(match):
    indent, name = match.groups()
    launcher = '' if name == 'main' else f'{indent}@JvmStatic fun main() = {name}()\n'
    return f'{launcher}{indent}@JvmStatic\n{indent}fun {name}()'


def constructor_tags(kind, variants):
    enum = '  enum class Tags { ' + ', '.join(variants) + ' }'
    if kind == 'sealed interface':
        cases = '\n'.join(f'    is {name} -> Tags.{name}' for name in variants)
        getter = 'when (this) {\n' + cases + '\n  }'
    elif kind == 'enum class':
        getter = 'Tags.entries[ordinal]'
    else:
        getter = f'Tags.{variants[0]}'
    return enum + '\n  val tag: Tags get() = ' + getter


def project(literate, kotlin):
    tags = {}
    families = {}
    for block, implementation in parts(literate, paper=False):
        if block.kind != 'code' or implementation is not None:
            continue
        heads, _, singletons = record_headers(block.text, block.line, families)
        if heads:
            # The frontend identifies declarations and ignores methods, properties
            # and nested expressions. Preserve the order of the constructor headers.
            name, *variants = [re.match(r'\w+', block.text[pos:])[0] for pos in sorted(heads)]
            tags[name] = singletons[1] if singletons else variants or [name]

    # The pinned tangler separates its top-level declarations by a blank line.
    declarations = re.split(r'\n\n(?=[^\s}])', kotlin)
    for i, declaration in enumerate(declarations):
        root = re.match(r'(sealed interface|data class|data object|enum class) (\w+)', declaration)
        if not root or root[2] not in tags:
            continue
        enum = constructor_tags(root[1], tags.pop(root[2]))
        body = declaration.rstrip()
        # Kotlin needs the result type for a recursive expression-bodied reader.
        # The pinned tangler also emits == at that nested definition sign.
        body = re.sub(r'^(    fun read\(s : DataInputStream\)) ==? when ',
                      rf'\1 : {root[2]} = when ', body, flags=re.MULTILINE)
        if body.endswith('}'):
            body = body[:-1].rstrip()
        else:
            body += ' {'
        if root[1] == 'enum class':
            body += ';'
        declarations[i] = body + '\n' + enum + '\n}' + declaration[len(declaration.rstrip()):]
    if tags:
        raise ValueError(f'JVM declarations missing for {", ".join(tags)}')
    kotlin = '\n\n'.join(declarations)
    kotlin = re.sub(r'\b(\w+)::tags\b', r'\1.Tags', kotlin)
    kotlin = re.sub(r'\bthis::tag\b', 'this.tag', kotlin)
    # In a trailing lambda the final parameter's type ends at the arrow. The
    # tangler can misread that arrow as the start of a Kotlin function type.
    kotlin = re.sub(r'(\{ (?:\w+\s*:\s*[\w.]+, )*\w+\s*:\s*)\(([\w.]+)\)->$',
                    r'\1\2 ->', kotlin, flags=re.MULTILINE)
    # The pinned tangler expands receiver calls such as s ▸readTag?, but leaves
    # the nullable method's declaration and its unqualified call in surface syntax.
    kotlin = re.sub(r'^([ \t]*(?:fun <T> DataInputStream\.)?)readTag\?\(',
                    r'\1readTagOrNull(', kotlin, flags=re.MULTILINE)
    kotlin = re.sub(r'^([ \t]*)whileNotNull\(val (\w+) = (.+)\) \{$',
                    r'\1while (true) {\n\1  val \2 = \3 ?: break', kotlin, flags=re.MULTILINE)
    return re.sub(r'^([ \t]*)(?:fun @Main |@Main\n\1fun )(\w+)\(\)', entry_point,
                  kotlin, flags=re.MULTILINE)


if __name__ == '__main__':
    source, output = map(Path, sys.argv[1:])
    output.write_text(project(source.read_text(), output.read_text()), encoding='utf-8')
