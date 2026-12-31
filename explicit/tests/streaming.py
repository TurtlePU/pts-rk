"""Observe proof output through a pipe while the claimed classifier is withheld."""
import os
import select
import subprocess
import sys

HEADER = b"Explicit PTSrk Proof Certificate v7\n\x01"
NATIVE_U = bytes.fromhex("00 00")
NATIVE_ID = bytes.fromhex("03 00 00 01 00")
U = bytes.fromhex("00 00")


def receive(pipe, expected):
    received = bytearray()
    while len(received) < len(expected):
        if not select.select([pipe], [], [], 10)[0]:
            raise AssertionError(f"Elaborator blocked after {received.hex()}, expected {expected.hex()}")
        part = os.read(pipe.fileno(), len(expected) - len(received))
        assert part, "Elaborator closed stdout before emitting the expected proof"
        received.extend(part)
    assert received == expected, (received.hex(), expected.hex())


def exercise(command, claim, accepted):
    chunks = [
        (b"", HEADER),
        (b"\x02" + NATIVE_ID + bytes.fromhex("00 07"),
         U + bytes.fromhex("01 00 03") + U + bytes.fromhex("00 07 02") + U + U),
    ]
    with subprocess.Popen(command + ["elaborate"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc:
        try:
            for source, expected in chunks:
                proc.stdin.write(source)
                receive(proc.stdout, expected)
            tail, errors = proc.communicate(claim, timeout=10)
        finally:
            if proc.poll() is None:
                proc.kill()
    assert proc.returncode == (0 if accepted else 1), errors
    certificate = b"".join(expected for _, expected in chunks) + tail
    check = subprocess.run(command + ["check"], input=certificate, capture_output=True, timeout=10)
    assert (check.returncode == 0) == accepted, (certificate.hex(), check.stderr)
    return tail


def invalid_application(command):
    # The argument Π(x:U).U has rank one; the identity expects an argument of type U.
    subject = b"\x02" + NATIVE_ID + b"\x04" + NATIVE_U + NATIVE_U
    prefix = HEADER + U + bytes.fromhex("01 00 03") + U + U + U + b"\x04"
    with subprocess.Popen(command + ["elaborate"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc:
        try:
            proc.stdin.write(subject)
            receive(proc.stdout, prefix)
            assert proc.wait(timeout=10) == 1
            assert proc.stdout.read() == b""
        finally:
            if proc.poll() is None:
                proc.kill()
    assert subprocess.run(command + ["check"], input=prefix, capture_output=True, timeout=10).returncode == 1


if __name__ == "__main__":
    commands = (["java", "-jar", sys.argv[1]], ["node", "tools/run.mjs"])
    for claim, accepted in [(NATIVE_U, True), (b"\x02" + NATIVE_ID + NATIVE_U, True),
                            (bytes.fromhex("00 01"), False), (NATIVE_U + b"\xff", False)]:
        jvm, wasm = [exercise(cmd, claim, accepted) for cmd in commands]
        if accepted:
            assert jvm == wasm
            if claim == NATIVE_U:
                assert jvm == b"\x08" + U
            else:
                assert len(jvm) > len(b"\x08" + U)
    for cmd in commands:
        invalid_application(cmd)
    # Exercise multi-page input and compare the entire output stream.
    # Each node applies λ(x:U).λ(y:U).x to its two children.
    subject = NATIVE_U
    selector = b"\x02\x02" + bytes.fromhex("03 00 00 03 00 00 01 01")
    for _ in range(13):
        subject = selector + subject + subject
    assert len(subject) > 65536
    certificates = [subprocess.run(cmd + ["elaborate"], input=subject + NATIVE_U,
                                   capture_output=True, check=True, timeout=30).stdout for cmd in commands]
    assert len(certificates[0]) > 65536 and certificates[0] == certificates[1]
    subprocess.run(commands[1] + ["check"], input=certificates[0], capture_output=True, check=True, timeout=30)
    print("Both elaborators emitted subject proofs before reading the classifier and preserved child proofs on rejection.")
