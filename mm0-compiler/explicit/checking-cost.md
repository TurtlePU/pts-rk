# The cost of checking an MM0 proof directly and through Explicit PTS-rk

The pinned tutorial, HOL and Peano supply 111 public theorem names. Seventeen generated proofs exercise repeated short calls, wide definitions and shared chains of increasing depth. Direct MM0 authenticated all 20 source files. For all 128 exports the independent recipient and both stock kernels accepted the same certificate. Every real certificate and interpretation reproduced its reviewed SHA-256. [Corpus qualification](../README.md#qualify-the-explicit-compiler) · [Per-theorem measurements](checking-costs.tsv)

## Matched public theorems

These are the last public theorems in the three files. The MMB column is the size passed to the direct verifier. Proof instruction counts cover the translated prefix. The width pair gives the widest source assertion and the widest source assertion or definition in that prefix. For example, the full Peano file has 243,523 theorem-proof instructions, of which 219,774 precede or belong to `ljoinS`.

| Theorem | MMB bytes | Proof instructions | Source widths M / Mᵣ (bytes) | XPR7 bytes | Largest classifier (bytes) |
|---|---:|---:|---:|---:|---:|
| tutorial `id` | 1,351 | 36 | 50 / 50 | 793 | 5 |
| hol `ONTO` | 38,518 | 14,721 | 154 / 154 | 162,246 | 11 |
| peano `ljoinS` | 637,131 | 219,774 | 201 / 201 | 2,927,643 | 11 |

| Theorem | MM0 call / unfold instructions | Compiler call / unfold node visits | Stock lookups / distinct slots | Repeated classifier bytes |
|---|---:|---:|---:|---:|
| `id` | 37 / 0 | 23 / 0 | 10 / 5 | 10 |
| `ONTO` | 15,905 / 1,168 | 10,220 / 1,168 | 2,493 / 1,205 | 2,576 |
| `ljoinS` | 229,607 / 10,315 | 147,150 / 10,315 | 47,239 / 23,941 | 46,596 |

Across all 128 cases, call-node visits never exceeded executed call-unifier instructions, and definition-node visits exactly matched executed unfolding instructions for the same prefix. The largest classifier observed anywhere was 11 bytes. The certificate records every proof instruction, including those outside the unifier. For `ljoinS` the stock kernel also made 485,862 recursive weakening comparisons and no substitution comparisons. The stage timings include this work.

## Time and peak memory

Each cell gives **median milliseconds / peak MiB** on an Apple M1 Pro with 16 GiB of RAM running macOS 27.2.1. Direct checking authenticates the full file. On the translated side, delivering a checked theorem to an independent recipient entails public reconstruction and a stock check. The component figures include process startup.

| Theorem | Direct MM0 | Producer | Public reconstruction | Stock Wasm | Stock JVM |
|---|---:|---:|---:|---:|---:|
| `id` | 2.0 / 1.9 | 47.7 / 41.8 | 45.5 / 41.7 | 39.3 / 37.5 | 68.6 / 64.4 |
| `ONTO` | 2.0 / 2.0 | 138.0 / 91.8 | 99.3 / 73.4 | 43.5 / 40.2 | 86.8 / 77.9 |
| `ljoinS` | 4.8 / 2.6 | 733.7 / 174.5 | 387.4 / 170.0 | 103.0 / 59.1 | 154.3 / 121.1 |

For Peano’s `ljoinS`, the complete producer command took 810 ms with Wasm and 853 ms with the JVM. The independent public-check command took 480 and 533 ms respectively. These are individual end-to-end runs. The direct C verifier is faster and uses less resident memory on all three files. For the largest export, constructing and replaying the certificate accounts for more of the translated workflow than either stock kernel.

For that theorem the producer spent 8.1 ms reading the public model, 389.6 ms emitting and 265.1 ms checking its output. The independent recipient spent 6.9 ms reading the public model, 71.7 ms reading the certificate layout and 246.8 ms replaying it. Each figure is the median of a separately timed interval already included in its stage. Computing the 2,092-byte interpretation pin from the parsed inputs took 181.8 ms in a separate run. A recipient can reuse the supplied pin.

## Repeated calls and wide definitions

| Family | Proof instructions | Mᵣ bytes | XPR7 bytes | MM0 call / unfold instructions | Compiler call / unfold visits | Stock lookups | Repeated classifier bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8 short calls | 19 | 12 | 479 | 24 / 0 | 8 / 0 | 18 | 34 |
| 2,048 short calls | 4,099 | 12 | 90,313 | 6,144 / 0 | 2,048 / 0 | 4,098 | 8,194 |
| Width 4 × 16 unfolds | 229 | 31 | 3,651 | 171 / 80 | 79 / 80 | 127 | 316 |
| Width 128 × 16 unfolds | 353 | 155 | 5,513 | 171 / 2,064 | 79 / 2,064 | 127 | 316 |
| Width 64 × 1 unfold | 79 | 91 | 1,460 | 6 / 65 | 4 / 65 | 7 | 8 |
| Width 64 × 64 unfolds | 961 | 91 | 14,439 | 699 / 4,160 | 319 / 4,160 | 511 | 1,324 |
| Depth 64 × 64 actuals | 1,087 | 154 | 16,203 | 699 / 4,160 | 319 / 4,160 | 511 | 764 |
| Depth 128 × 128 actuals | 2,175 | 282 | 32,656 | 1,403 / 16,512 | 639 / 16,512 | 1,023 | 1,532 |

With 2,048 calls to the same one-premise axiom, MM0 executes 6,144 call-unifier instructions. Each host replay visits 2,048 call-schema nodes. The stock kernel consults a single two-byte classifier 4,098 times. For r calls the exact counts are 3r, r and 2r + 2. Thus reusing a tiny statement many times costs linear work in both checkers.

For a shallow k-ary definition with every child pointing to the same argument, each unfolding inspects k + 1 operand pairs, including repeated references. Direct MM0 executes exactly k + 1 unifier instructions. The shifted unary family instead unfolds a depth-k body at k distinct actuals, reusing one source chain. Both checkers incur k(k + 1) visits or instructions even though the source occupies O(k) words and its maximum assertion is always 20 bytes. This is the reason to include definition bodies in Mᵣ. The proven bounds remain O(N) certificate size, at most 35 bytes per classifier, O(N Mᵣ) replay and O(N) stock-checker work and space on emitted files. The measurements establish the comparison with actual MM0 work for these inputs. A bound relative to the exact instruction count of every possible MM0 run would require a separate proof. [Fixture generation](../tests/fixtures/cost-families.mjs) · [Proof and cost model](release-proof.md)

## What each measurement includes

The source verifier reads the public MM0 text and authenticates the **whole** stripped MMB. Each file has one direct measurement per trial, shared by every name exported from that file. For an operation-by-operation comparison, the C verifier also reports cumulative counters at the end of each public theorem. The translator includes every declaration through that theorem, including private lemmas. The direct time and peak repeated in each Peano row refer to the same three trials for the file. The input record includes the work after the last public theorem as well. [Whole-file counts and tool identities](../../docs/direct-r-handoff/verification/mm0-compiler/linear-release-8c-2026-12-14.json)

| Stage | Inputs and work |
|---|---|
| Direct MM0 | The unmodified, specification-aware `mm0-c` authenticates one MM0/MMB pair. |
| Producer | With that authentication already paid for, the compiler resolves and reads the public model once, emits XPR7, checks its own output against the same model and writes the file. |
| Public reconstruction | A fresh process receives only the public text, theorem name, chosen interpretation and XPR7. It reads the layout, reconstructs the claim and checks its proof links. |
| Stock Wasm or JVM | An unmodified kernel checks the complete XPR7 on standard input. Each backend is an alternative. The independent recipient needs public reconstruction and one stock run. |

For a single export, the producer CLI pays for direct authentication, the producer stage and one stock run. The public parser is included once in the producer stage. Its timing and the emitter and self-check timings are disjoint columns in the raw samples. A separate recipient reads the public model once on its own machine. Supplying the interpretation pin is part of the interface. Regenerating it from the authenticated source, when desired, is timed separately. The samples also give wall times for the complete compile and public-check commands on each corpus endpoint, including the producer’s fixed verifier-build control and output installation. [Stage implementations](../bench/stages.mjs) · [Raw process samples](../../docs/direct-r-handoff/verification/mm0-compiler/linear-release-8c-samples-2026-12-14.tsv.gz)

Each component runs in a fresh process, sequentially, including runtime startup and file I/O. Wall times are medians of three trials. Memory is the largest peak resident set of those three, obtained from the operating system for the measured process. Each peak applies to that process alone. The JVM figure includes the runtime outside its 64 MiB heap. Full CLI timings include orchestration and child processes and are recorded separately. Timings use the stock binaries. Temporary copies of the C and Wasm sources supply the operation counts in an untimed pass. The original Wasm source must assemble byte-for-byte to the binary being timed. [Counter definitions](../bench/counters.py)

## Reading the per-theorem data

Each row identifies its public file, theorem, interpretation digest and certificate digest. Sizes are bytes. `prefixEnd` is the byte offset after the selected declaration. `P` counts all private and public theorem proof instructions in that prefix, excluding terminators. `M` is the maximum serialized assertion width and `Mr` additionally includes definitions, with their formal descriptors and deduplicated bodies. `D` counts the cheaper of the logical declaration fields and the shared physical directory plus one kind per packet. `declBytes` and `proofBytes` partition XPR7, including adapters. `largest` and `finalBytes` distinguish the widest classifier anywhere from the classifier of the final entry. [All 128 rows](checking-costs.tsv) · [Size theorem](release-proof.md)

The direct unifier counters distinguish definition declarations (`defHeaderU`), assertion declarations (`endU`), proof-level calls (`callU`) and unfoldings (`unfoldU`). Each counts executed instructions, excluding the terminator. The compiler counts the distinct schema nodes visited per call and every popped operand pair per definition match, including repeated references. The independent public replay must reproduce those counts exactly. The process measurements also include public parsing, scope checks, hashing and output construction or reconstruction.

The stock Wasm observer records the absolute statement slot actually looked up and every recursive entry into the weakening and substitution comparisons. An independent scan of the emitted instructions must predict the identical per-slot histogram. `lookupBytes` charges the serialized width of the cited classifier at each access. `repeatedBytes` omits the first access to each slot. This measures the cost of rereading statements in the wire model. The stock kernel works on decoded terms, so actual structural comparisons have their own counters. [Operation census and byte checks](../bench/stages.mjs)

## Reproduction

Use the specification-aware MM0 tools and pinned checkout from the compiler guide, Python 3.10 or later on macOS or Linux, a C compiler and WABT. Run from the repository root. The driver rebuilds the stripped inputs, checks the reviewed digests for every real theorem, and checks the exact count formulas for the synthetic families. It writes the named cases, every individual process sample and per-file counters under a fresh directory. Add `--quick --trials 1` to exercise the tutorial and one case from each family. [Compiler toolchain](../README.md#qualify-the-explicit-compiler) · [Measurement driver](../bench/checking_cost.py)

```sh
bash explicit/tools/build-kernels.sh
python3 mm0-compiler/bench/checking_cost.py /tmp/mm0-costs --mm0 "$MM0_SOURCE"
```
