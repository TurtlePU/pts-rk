# Checking the internal consistency witness

Theorem 1 constructs a closed annotated PTS-rk term `t` and its type `K`. The construction proves `⊢ K : 𝒰 3` and `⊢ t : K`. For any proof number `p` and trace `w` that the published checker accepts as a derivation of Bottom, it produces a closed `u` with `⊢ u : K → Bottom` and `⊢ u t : Bottom`. Both judgments use the original ranked typing relation and the same witness `t`. [Paper](../../internal-consistency/internal-consisteny.pdf) · [Annotated syntax and typing rules](kernel/) · [Certificate and byte checker](../../internal-consistency/certificate/)

| Rocq declaration | What it provides |
| --- | --- |
| [DirectWindowSource.Export.formed and typed](rocq/DirectWindowSource/Export.v) | The terms `K` and `t`, with both typing derivations. |
| [DirectConstructiveWindow.DirectStatement.positive, actual_search and contradiction](rocq/DirectConstructiveWindow/DirectStatement.v) | The typing of `t`, a verified ledger for each pair `p,w`, and the two typing judgments for an accepting pair. These signatures have no classical premise. |
| [DirectConstructiveWindow.Endpoint.refuter and application](rocq/DirectConstructiveWindow/Endpoint.v) | The constructive refuter and its application to `t`. |

## Build the proof

Use OCaml 4.14.2, Rocq Core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2 and GNU Make. Activate that switch and run the following in this directory.

```sh
make -j4 constructive
make check-constructive
```

The first command builds the constructive theorem from the packaged sources. The second runs the independent Rocq kernel checker on its dependency closure. To compile and check the modules cited throughout the paper, run

```sh
make -j4 paper
make check-paper
```

The [source index](checks/paper-sources.tsv) lists all 55 cited Rocq files with their original path, packaged path, logical module name and SHA-256. These roots reach 5,565 project sources. The Makefile computes dependencies with `rocq dep`; `kernel/` has logical prefix `PTSrk`, and `rocq/` preserves the other logical paths. Reduce `-j4` if memory is limited.

## Earlier H/R proof

The earlier proof obtains a dependent pair consisting of a closed annotated term and its typing derivation at the finite-diagram interpretation of the consistency sentence. Its witness takes classical double-negation elimination as an explicit argument. The checker application and witness remain available as separate release targets. [Archived paper](../../internal-consistency/archive/h-r/Internal-consistency.pdf) · [Witness](rocq/FiniteReflection/Witness.v) · [Checker application](rocq/FiniteReflection/Use.v)

```sh
make -j4 archived
make check-archived
```

With no target, `make` builds both the constructive and the archived theorems. `make check` kernel-checks both. The archived audit loaded 5,360 objects including 211 toolchain libraries, checked 13 marked declarations and matched the pristine toolchain assumption inventory. The release comparison matched the SHA-256 of all 5,149 project objects reused from that audit.

## Pakhomov companion results

The earlier edition quotes the [reverse translation](pakhomov/rocq/Hw/EAHReverseTranslation.v) and the [internal consistency theorem for the weak set theory](pakhomov/rocq/Hw/HConsistencyNativeComplete.v). Their original sources and dependency closure have a [separate build](pakhomov/) using Rocq Core 9.0.1, Stdlib 9.0.0 and OCaml 4.14.2. Activate that switch to run

```sh
make -C pakhomov -j4
make -C pakhomov check
```

The companion [source hashes](pakhomov/source-sha256.json) match the original Hw release manifest at SHA-256 `bab80491ed345bd5d41e91483d96203736ccb4027c9421ed8d5e2a71c397520b`. The main build uses the 9.2-compatible Hw sources under `rocq/Hw/`. Both vendored first-order libraries include their upstream license and revision information. [Undecidability](rocq/Undecidability/UPSTREAM.json) · [FOL](rocq/FOL/UPSTREAM.json)
