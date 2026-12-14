"""Re-encode one old normsubst term, or one subject/classifier pair, from stdin to stdout."""
import sys


def put_nat(result, value):
    width, bits = 1, 7
    while value >> bits:
        bits += 8 * width - 1
        width *= 2
    field = bytearray(width)
    for pos in range(width, 0, -1):
        boundary = (pos & (pos - 1)) == 0
        field[pos - 1] = value & (127 if boundary else 255)
        if boundary and pos < width:
            field[pos - 1] |= 128
        value >>= 7 if boundary else 8
    result.extend(field)


def migrate(source, v6=False):
    result = bytearray()
    position = 0

    def take():
        nonlocal position
        if position == len(source):
            raise ValueError("Truncated term")
        position += 1
        return source[position - 1]

    for _ in range(2):
        pending = 1
        while pending:
            tag = take()
            result.append(tag)
            pending -= 1
            if tag == 0:
                if v6:
                    high = take()
                    rank = high & 127
                    for _ in range(7 if high >= 128 else 1):
                        rank = (rank << 8) | take()
                else:
                    rank = 0
                    while (digit := take()) != 0:
                        rank = rank * 255 + digit
                        if rank >= 1 << 63:
                            raise ValueError("Rank exceeds the 63-bit Nat field")
                put_nat(result, rank)
            elif tag == 1:
                put_nat(result, int.from_bytes(bytes(take() for _ in range(4)), "little"))
            elif tag in (2, 3, 4):
                pending += 2
            else:
                raise ValueError(f"Unknown constructor tag {tag}")
        if position == len(source):
            return result
    raise ValueError("Trailing input")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-v6", action="store_true", help="read two/eight-byte ranks instead of base-255 ranks")
    args = parser.parse_args()
    try:
        sys.stdout.buffer.write(migrate(sys.stdin.buffer.read(), args.from_v6))
    except ValueError as error:
        sys.exit(str(error))
