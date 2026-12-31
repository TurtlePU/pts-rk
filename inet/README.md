# Explicit PTS-rk interaction nets

The [Rust runtime](../runtime/src/serial.rs) embeds two complete rule tables
generated from the [local Rocq checkers](../theories/ExplicitPTS/research/RadixPhysicalVerification.v).
Use **compact** for a file of theorems with global references and **tree**
for one sequent with a context. Only the compact checker has an XPR7 converter.

| Machine | Symbols | Rules | Maximum arity |
| --- | ---: | ---: | ---: |
| [Compact](generated/compact_machine.json.gz) | 11,605 | 31,350 | 17 |
| [Tree](generated/tree_machine.json.gz) | 4,455 | 13,002 | 12 |

## Run a check

Run these commands from the repository root. Cargo uses the checked-in
tables, so the build works without Rocq or OCaml.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
checker=runtime/target/release/pts-rk-runtime
printf 'Explicit PTSrk Proof Certificate v7\n\0' | "$checker" check
"$checker" check explicit/examples/consistency.xpr
```

The first example encodes an empty theorem file. Its 24-bit serial form
can also be supplied directly.

```sh
printf '000111000000100000000000\n' | "$checker" check-bits
```

- `check` converts an [XPR7 certificate](../explicit/FORMAT.md) and runs the compact net.
- `convert` prints the compact serial stream as ASCII bits.
- `check-bits` and `check-tree-bits` take ASCII bits in stream order and ignore whitespace.

Each command reads a file or standard input. A check prints `accept` or
`reject` on stdout and statistics on stderr. The exit code is 0 for
acceptance or conversion, 1 for rejection, and 2 for input or execution
errors. The timer includes graph construction and reduction. It excludes
XPR7 conversion and table loading.

## Reference runs

The [serial tests](../runtime/tests/serial.rs) check the interaction and
round counts below. A round contracts the active pairs present at its
start. Newly formed pairs wait for the next round.

| Machine | Input | Verdict | Bits | Interactions | Rounds |
| --- | --- | --- | ---: | ---: | ---: |
| Compact | Empty file | Accept | 24 | 8,953 | 7,881 |
| Compact | Extra trailing bit | Reject | 25 | 122 | 122 |
| Compact | Nested use | Accept | 2,496 | 1,852,396 | 540,780 |
| Compact | Changed rank | Reject | 2,496 | 1,853,075 | 544,293 |
| Compact | Cast | Accept | 1,624 | 289,168 | 240,550 |
| Compact | Changed redex mark | Reject | 1,624 | 288,030 | 239,412 |
| Tree | 𝒰₀ ∶ 𝒰₀ | Accept | 160 | 18,816 | 18,816 |
| Tree | 𝒰₀ ∶ 𝒰₁ | Reject | 160 | 18,998 | 18,998 |

The compact machine accepted [consistency.xpr](../explicit/examples/consistency.xpr)
(9,289 bytes, 731,880 serial bits) in 345,084,335 interactions and
70,674,157 rounds. One release run on an Apple M5 Max took 112.521 s
inside `SerialMachine::check`, about 3.07 million interactions per second.
Peak process RSS was 2.37 GiB. A separate table build ran concurrently.

## Regenerate the tables

The generator uses the current checkout, including local edits under
`theories/`. It needs Bash, GNU Make, Python 3, gzip, tar and an OCaml
environment with Rocq, its standard library and Equations. Tested with
Rocq 9.2, rocq-stdlib 9.1, Equations 1.3.2 and OCaml 4.14.2 on macOS.

```sh
JOBS=8 ./inet/build.sh
git diff --exit-code -- inet/generated
```

The build runs in a temporary directory. [qualify.py](qualify.py) expands
simple module aliases in the build copy to keep Rocq's module environments
small. [Extract.v](Extract.v) calls `RadixPhysicalVerification.compiled`
once per machine, sharing the resulting partition between the net and
its alphabet. The argument `1` selects a word-width multiplier of 2.

[RadixMinimizeExtraction.v](../theories/ExplicitPTS/research/RadixMinimizeExtraction.v)
provides OCaml indexes. [row_cache.ml](row_cache.ml) evaluates independent
rows in worker processes, then reads them in catalog order. The Rocq code
computes the rows, refines the partition and selects representatives.
[dump.ml](dump.ml) assigns IDs and enumerates every defined interaction.
[pack.py](pack.py) resolves local wire names and emits the graphs.
[Examples.v](Examples.v) checks the reference decisions for the four
[compact examples](generated/compact-examples.json).

## Verify a checkout

```sh
python3 inet/verify.py
cargo test --release --locked --manifest-path runtime/Cargo.toml -- --include-ignored
```

The Python check validates the serial interfaces, rule counts, pair order,
symbol references and wiring. Each port and boundary slot must occur exactly
once. The Rust tests cover both machines, all streams through eight bits,
the Rocq examples, universe judgments and casts with a changed redex mark.

The [Rocq theorem](../theories/ExplicitPTS/research/RadixPhysicalVerification.v)
`same_trace` preserves the verdict, rounds and work of a source trace under
state minimization. For an input of n bits, `serial_verification` gives
linear parallel depth for both machines, O(n log n) work for compact
and O(n) work for tree. The Rust evaluator executes each round on one thread.

The generator builds dependencies with `-vos`, which skips opaque proof
bodies. Full proof checking is a separate Rocq build. The theorem concerns
the serial bitstream machine. The XPR7 converter, extraction support code,
JSON serialization and Rust evaluator are outside that proof.

## Serial encoding and table layout

The [record codec](../theories/ExplicitPTS/RecordCodec.v) uses four words
per prefix record. They give the opcode, payload, exclusive end position in
records and a final zero. For q words the width is 2 × ceil(log₂(q + 2))
bits, least significant bit first. An empty bitstream is rejected.

Each gzip file contains a JSON object with format `pts-rk-inet-v1`.
Symbol IDs are local indices into `symbols`. The `arity` field counts
auxiliary ports. The exporter uses the Rocq `positive` flag to list pairs
in positive then negative order. Rust looks up unordered symbol pairs.

A graph lists its symbol IDs in `agents` and undirected endpoint pairs
in `wires`. In an endpoint `[agent, port]`, port 0 is principal and
auxiliary ports start at 1. An endpoint `[-1, slot]` names a zero-based
boundary slot. For a rule, the slots list the first agent's auxiliaries
followed by the second agent's auxiliaries. A wire between slots forwards
the connection directly.

The controller's slot 0 is the public output. Slot 1 connects to the
first input agent. Each bit selects a unary agent from `input.digits`
whose auxiliary connects to the next principal. The nullary `input.end`
terminates the stream. After reduction the entire graph must match
`output.accept` or `output.reject`, a single nullary agent at the root.
