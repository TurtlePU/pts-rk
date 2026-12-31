import gzip
import json
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def check(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        data = json.load(stream)
    require(data["format"] == "pts-rk-inet-v1", "unknown schema")
    require(data["width_multiplier"] == 2, "unexpected word width multiplier")
    tags = data["symbols"]
    for symbol in tags:
        require(
            type(symbol["positive"]) is bool
            and type(symbol["arity"]) is int
            and symbol["arity"] >= 0,
            "invalid symbol",
        )

    def tag(i):
        require(type(i) is int and 0 <= i < len(tags), f"unknown symbol {i}")
        return tags[i]

    def check_graph(net, boundary):
        ports = {(-1, i) for i in range(boundary)}
        for j, symbol_id in enumerate(net["agents"]):
            ports.update((j, p) for p in range(tag(symbol_id)["arity"] + 1))
        for x, y in net["wires"]:
            for i, p in (x, y):
                require(
                    type(i) is int and type(p) is int and (i, p) in ports,
                    f"invalid or repeated endpoint {(i, p)}",
                )
                ports.remove((i, p))
        require(not ports, f"unconnected ports {ports}")

    reader = data["input"]
    controller = reader["controller"]
    check_graph(controller, 2)
    (head,) = [
        b
        for edge in controller["wires"]
        for a, b in (edge, edge[::-1])
        if a == [-1, 1]
    ]
    require(head[0] >= 0 and head[1] == 0, "reader needs a principal port")
    start = controller["agents"][head[0]]
    initial_pairs = {(t, start) for t in reader["digits"] + [reader["end"]]}
    rules = data["rules"]
    require(rules and len(rules) == data["rule_count"], "incorrect rule count")
    previous_pair = (-1, -1)
    for rule in rules:
        p, n = rule["pair"]
        require(tag(p)["positive"] and not tag(n)["positive"], "wrong polarity")
        require((p, n) > previous_pair, f"unordered or duplicate ({p},{n})")
        previous_pair = (p, n)
        initial_pairs.discard(previous_pair)
        check_graph(rule, tag(p)["arity"] + tag(n)["arity"])

    require(not initial_pairs, "missing initial interaction")
    zero, one = reader["digits"]
    require(zero != one, "identical digits")
    for t, arity in [(zero, 1), (one, 1), (reader["end"], 0)]:
        require(
            tag(t) == {"positive": True, "arity": arity}, "bad stream symbol"
        )
    for key in ("accept", "reject"):
        net = data["output"][key]
        check_graph(net, 1)
        (symbol_id,) = net["agents"]
        require(
            tag(symbol_id) == {"positive": True, "arity": 0}, "invalid answer"
        )
    require(
        data["output"]["accept"]["agents"]
        != data["output"]["reject"]["agents"],
        "identical answers",
    )
    print(
        f"{path}: {len(tags)} symbols, {len(rules)} rules, "
        f"max arity {max(t['arity'] for t in tags)}, "
        f"max RHS agents {max(len(rule['agents']) for rule in rules)}"
    )


if __name__ == "__main__":
    table_dir = Path(__file__).with_name("generated")
    for filename in sys.argv[1:] or [
        table_dir / f"{name}_machine.json.gz" for name in ("compact", "tree")
    ]:
        check(Path(filename))
