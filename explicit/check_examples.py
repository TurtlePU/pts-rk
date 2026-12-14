"""Reproducible checks for Sections 3, 5 and 6. Run with Python 3.

Syntax consists of de Bruijn indices, atom strings, and binary nodes
P (product), L (lambda), and @ (application). These checks concern the
syntactic algorithms only. They are independent of typing assumptions.
The routing test is a model of the operations on leaves, not a simulator
of the individual active-pair rewrites.
"""
from collections import Counter
import random


def generate(rng, size, depth):
    if size < 2 or rng.randrange(6) == 0:
        if depth and rng.randrange(3):
            return rng.randrange(depth)
        return rng.choice(["c1", "c2", "r0", "r1"])
    left = rng.randrange(1, size)
    tag = rng.choice(["P", "L", "@"])
    return (tag, generate(rng, left, depth),
            generate(rng, size - left, depth + (tag != "@")))


def map_vars(tree, apply, depth=0):
    if isinstance(tree, int):
        return apply(tree, depth)
    if isinstance(tree, str):
        return tree
    tag, left, right = tree
    return (tag, map_vars(left, apply, depth),
            map_vars(right, apply, depth + (tag != "@")))


def substitute(body, argument):
    """Reference implementation using recursive capture-avoiding substitution."""
    def action(index, depth):
        if index < depth:
            return index
        if index > depth:
            return index - 1
        return map_vars(argument, lambda i, h: i if i < h else i + depth)
    return map_vars(body, action)


def preorder(tree, depth=0):
    """Yield the token, its depth relative to the root, and the rooted subtree."""
    if not isinstance(tree, tuple):
        yield tree, depth, tree
        return
    tag, left, right = tree
    yield tag, depth, tree
    yield from preorder(left, depth)
    yield from preorder(right, depth + (tag != "@"))


def closed(tree):
    return all(not isinstance(k, int) or k < j for k, j, _ in preorder(tree))


def flatten(tree):
    return [token for token, _, _ in preorder(tree)]


def stream(body, argument):
    for k, j, _ in preorder(body):
        if not isinstance(k, int) or k < j:
            yield k
        elif k > j:
            yield k - 1
        else:
            for z, h, _ in preorder(argument):
                yield z + j if isinstance(z, int) and z >= h else z


def describe(body, target):
    """First occurrence test. Use Python slices as a reference interval oracle."""
    assert closed(target)
    source = list(preorder(body))
    dest = list(preorder(target))
    if len(source) > len(dest):
        return False
    if any(isinstance(k, int) and k > j for k, j, _ in source):
        return False
    holes = [i for i, (k, j, _) in enumerate(source) if k == j]
    if not holes:
        return body == target
    candidate = dest[holes[0]][2]
    if not closed(candidate):
        return False
    segment = flatten(candidate)
    if len(source) + len(holes) * (len(segment) - 1) != len(dest):
        return False
    text = flatten(target)
    count = 0
    for i, (k, j, _) in enumerate(source):
        start = i + count * (len(segment) - 1)
        if k == j:
            if text[start:start + len(segment)] != segment:
                return False
            count += 1
        elif text[start] != k:
            return False
    return ("candidate", candidate)


def matches(answer, argument):
    if isinstance(answer, bool):
        return answer
    return closed(argument) and argument == answer[1]


def substitution_checks():
    rng = random.Random(23100)
    stats = Counter()
    for _ in range(25000):
        depth = rng.randrange(5)
        body = generate(rng, rng.randrange(1, 16), depth + 1)
        v = generate(rng, rng.randrange(1, 10), depth)
        w = generate(rng, rng.randrange(1, 10), 0)
        expected = substitute(body, v)
        for t in (expected, generate(rng, rng.randrange(1, 12), depth)):
            assert (list(stream(body, v)) == flatten(t)) == (expected == t)
            stats["inline"] += 1
        for t in (generate(rng, rng.randrange(1, 12), 0), substitute(body, w), expected):
            if not closed(t):
                continue
            answer = describe(body, t)
            for arg in (v, w):
                agree = matches(answer, arg)
                assert agree == (substitute(body, arg) == t), (body, arg, t, answer)
                stats["closed-match" if agree else "closed-mismatch"] += 1
    # A variable free in the candidate must not be captured inside the target.
    assert not matches(describe(("P", "r0", 1), ("P", "r0", 0)), 0)
    assert substitute(("L", "r0", 1), 0) == ("L", "r0", 1)
    # The dependent example of Section 4.1.
    answer = describe(("P", 0, 1), ("P", "r0", "r0"))
    assert matches(answer, "r0") and not matches(answer, "r1")
    assert not matches(describe(("P", 0, 1), ("P", "r0", 0)), "r0")
    print("Substitution checks", dict(stats))


def swap(values, root_bit):
    """Recursive swap on a perfect tree, represented by the list of leaves."""
    half = len(values) // 2
    left, right = values[:half], values[half:]
    if root_bit == 0:
        return right + left
    return swap(left, root_bit - 1) + swap(right, root_bit - 1)


def sort_by_partners(values):
    height = len(values).bit_length() - 1
    assert len(values) == 1 << height
    for width in range(1, height + 1):
        for j in reversed(range(width)):
            others = swap(values, height - 1 - j)
            updated = []
            for i, (local, other) in enumerate(zip(values, others)):
                descending = bool(i & (1 << width))
                high = bool(i & (1 << j))
                updated.append(max(local, other) if high != descending else min(local, other))
            values = updated
    return values


def routing_checks():
    rng = random.Random(271828)
    trials = 0
    for height in range(1, 10):
        width = 1 << height
        addresses = list(range(width))
        for bit in range(height):
            assert swap(addresses, height - 1 - bit) == [i ^ (1 << bit) for i in addresses]
        for trial in range(12):
            values = [rng.randrange(1 << 20) for _ in addresses]
            lookups = [0 if trial == 0 else rng.randrange(width) for _ in addresses]
            data = [(i, 0, i, v) for i, v in enumerate(values)]
            requests = [(key, 1, i, 0) for i, key in enumerate(lookups)]
            sorted_records = sort_by_partners(data + requests)
            assert sorted_records == sorted(data + requests)
            # Sequential reference for the last-value prefix operation.
            answers = []
            for key, is_query, sender, value in sorted_records:
                if not is_query:
                    last_key, last_value = key, value
                else:
                    assert last_key == key
                    answers.append((sender, last_value))
            assert sort_by_partners(answers) == [(i, values[k]) for i, k in enumerate(lookups)]
            trials += 1
    print("Batched read checks", trials)


def word_count(bits, c):
    """Invert B = n * c * ceil(log2(n+2)), rejecting gaps."""
    low, high = 0, bits
    while low <= high:
        n = (low + high) // 2
        length = n * c * (n + 1).bit_length()
        if length == bits:
            return n
        if length < bits:
            low = n + 1
        else:
            high = n - 1
    return None


def read_tree(stream, c):
    # A stack of bits and a least-significant-digit-first binary counter.
    stack, digits, carries = [], [], 0
    for bit in stream:
        stack.append(bit)
        j = 0
        while j < len(digits) and digits[j]:
            digits[j] = 0
            j += 1
        if j == len(digits):
            digits.append(1)
        else:
            digits[j] = 1
        carries += j
    length = sum(d << i for i, d in enumerate(digits))
    assert length == len(stack) and carries <= length
    n = word_count(length, c)
    if n is None:
        raise ValueError("impossible bit length")
    width = c * (n + 1).bit_length()
    words = []
    for _ in range(n):
        word = [stack.pop() for _ in range(width)]
        words.append("".join(reversed(word)))
    assert not stack
    words.reverse()
    size = 1 << (max(1, n) - 1).bit_length()
    roots = words + [None] * (size - n)
    forks = 0
    while len(roots) > 1:
        roots = [(roots[i], roots[i + 1]) for i in range(0, len(roots), 2)]
        forks += len(roots)
    assert forks == size - 1
    return roots[0]


def stream_checks():
    def leaves(root, height):
        if not height:
            assert root is None or isinstance(root, str)
            yield root
        else:
            left, right = root
            yield from leaves(left, height - 1)
            yield from leaves(right, height - 1)

    rng = random.Random(1601)
    trials = 0
    for c in (2, 5):
        allowed = {n * c * (n + 1).bit_length(): n for n in range(1025)}
        for b in range(max(allowed) + 1):
            assert word_count(b, c) == allowed.get(b)
        for n in list(range(129)) + [2**j + d for j in range(8, 13) for d in (-2, -1, 0, 1)]:
            width = c * (n + 1).bit_length()
            words = [format(rng.getrandbits(width), f"0{width}b") for _ in range(n)]
            data = "".join(words)
            root = read_tree(iter(data), c)
            h = (max(1, n) - 1).bit_length()
            assert list(leaves(root, h)) == words + [None] * ((1 << h) - n)
            assert word_count(len(data) + 1, c) is None
            trials += 1
    print("Serial input checks", trials)


def layout_checks():
    """Compare alternating switches with single-bit partner distances."""
    for h in range(1, 7):
        size = 1 << h
        lanes = size * size
        switches, positions = {}, []
        for i in range(lanes):
            row = col = 0
            for level in range(2 * h):
                switch = (level, row, col)
                branch = switches.get(switch, 0)
                switches[switch] = 1 - branch
                assert branch == (i >> level) & 1
                if level % 2:
                    col = 2 * col + branch
                else:
                    row = 2 * row + branch
            positions.append((row, col))
        assert len(set(positions)) == lanes
        for bit in range(2 * h):
            distance = 1 << (h - 1 - bit // 2)
            for i, (row, col) in enumerate(positions):
                a, b = positions[i ^ (1 << bit)]
                delta = (abs(a - row), abs(b - col))
                assert delta == ((0, distance) if bit % 2 else (distance, 0))
    print("Switch layouts checked up to", lanes, "lanes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    stream_checks()
    layout_checks()
    substitution_checks()
    routing_checks()
