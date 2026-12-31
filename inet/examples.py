import json
from pathlib import Path

text = Path("samples.out").read_text().split("=", 1)[1].rsplit(":", 1)[0]
empty_bits, trailing_bits, nested_bits, changed_bits = json.loads(
    text.replace(";", ",")
)
if (
    trailing_bits != empty_bits + [False]
    or len(nested_bits) != len(changed_bits)
    or nested_bits == changed_bits
):
    raise ValueError("unexpected Rocq samples")
tests = [
    ("empty_file", empty_bits, True),
    ("trailing_bit", trailing_bits, False),
    ("nested_use", nested_bits, True),
    ("changed_rank", changed_bits, False),
]
cases = []
for name, stream, answer in tests:
    bits = "".join("1" if bit else "0" for bit in stream)
    cases.append({"name": name, "bits": bits, "accept": answer})
Path("compact-examples.json").write_text(json.dumps(cases, indent=2) + "\n")
