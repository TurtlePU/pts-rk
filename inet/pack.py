import json
from pathlib import Path
import sys


def flatten(tags, boundary, limit, equations):
    agents, edges = [], []
    wire_ends = {}
    occurrences = [0] * limit

    def link(a, b):
        for end, other_end in [(a, b), (b, a)]:
            if end[0] == -2:
                if end == other_end:
                    raise ValueError("isolated wire loop")
                if end in wire_ends:
                    peer = wire_ends.pop(end)
                    if peer[0] == -2:
                        del wire_ends[peer]
                    link(peer, other_end)
                elif other_end in wire_ends:
                    link(other_end, end)
                else:
                    wire_ends[end] = other_end
                    if other_end[0] == -2:
                        wire_ends[other_end] = end
                return
        edges.append([a, b])

    def visit(term):
        if isinstance(term, int):
            if not 0 <= term < limit:
                raise ValueError("invalid variable")
            occurrences[term] += 1
            return (-1 if term < boundary else -2, term)
        tag, children = term
        if not 0 <= tag < len(tags) or len(children) != tags[tag]["arity"]:
            raise ValueError("bad symbol or arity")
        index = len(agents)
        agents.append(tag)
        for port, child in enumerate(children, 1):
            link((index, port), visit(child))
        return (index, 0)

    for x, y in equations:
        link(visit(x), visit(y))
    if (
        wire_ends
        or limit < boundary
        or occurrences != [1] * boundary + [2] * (limit - boundary)
    ):
        raise ValueError("nonlinear or missing wire")
    return {"agents": agents, "wires": edges}


def header(path, tags, inputs, outputs):
    end, controller = inputs[""]
    digits = [inputs[k][0][0] for k in ("0", "1")]
    for bits, eq in inputs.items():
        stream = end
        for bit in reversed(bits):
            stream = [digits[int(bit)], [stream]]
        if eq != [stream, controller]:
            raise ValueError("unexpected input encoding")
    if end[1]:
        raise ValueError("stream terminator must be nullary")
    return {
        "format": "pts-rk-inet-v1",
        "machine": path.stem.removesuffix("_machine"),
        "width_multiplier": 2,
        "input": {
            "digits": digits,
            "end": end[0],
            "controller": flatten(tags, 2, 2, [[1, controller]]),
        },
        "output": outputs,
        "symbols": tags,
    }


def encode(value):
    return json.dumps(value, separators=(",", ":"))


def pack(path):
    tags, inputs, outputs = [], {}, {}
    count = 0
    totals = None
    with path.open() as source, path.with_suffix(".json").open("w") as f:
        for line in source:
            kind, *data = json.loads(line)
            if totals is not None:
                raise ValueError("trailing rows")
            if kind == "tag":
                i, is_positive, arity = data
                if i != len(tags):
                    raise ValueError("tag order")
                tags.append({"positive": is_positive, "arity": arity})
            elif kind == "rule":
                if count == 0:
                    h = header(path, tags, inputs, outputs)
                    f.write(encode(h)[:-1] + ',"rules":[\n')
                else:
                    f.write(",\n")
                p, n, limit, eqs = data
                if not (0 <= p < len(tags) and 0 <= n < len(tags)):
                    raise ValueError("unknown rule symbol")
                boundary = tags[p]["arity"] + tags[n]["arity"]
                graph = flatten(tags, boundary, limit, eqs)
                f.write(encode({"pair": [p, n], **graph}))
                count += 1
            elif kind == "output":
                b, limit, eqs = data
                outputs["accept" if b else "reject"] = flatten(
                    tags, 1, limit, eqs
                )
            elif kind == "input":
                bits, limit, eqs = data
                if limit != 1 or len(eqs) != 1:
                    raise ValueError("unexpected initial graph")
                inputs[bits] = eqs[0]
            elif kind == "done":
                totals = data
            else:
                raise ValueError(kind)
        if not count or totals != [len(tags), count]:
            raise ValueError("incomplete dump")
        f.write('\n],"rule_count":' + str(count) + "}\n")


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        pack(Path(filename))
