# Development handoff

The [main paper](Explicit_PTSrk.pdf) gives two bounds for compact theorem files. Section 3 proves the sequential word-RAM bound. Section 4 proves the serial interaction-net bound and derives the same time and work bounds for a CREW PRAM. The [extended version](Explicit-PTS-rk-extended.pdf) includes the standalone tree format. Both editions link their formal statements to the [Rocq coverage map](../theories/ExplicitPTS/README.md) and its source files.

## What the checker is meant to decide

In the [original PTS-rk](https://arxiv.org/abs/2610.25085), checking an ordinary judgment can require deciding β-convertibility. The draft asks the producer to give explicit annotations and, at each cast, two lists of marked single β-contractions ending at a common reduct. The checker verifies those contractions and the equality of the endpoints. Theorem 1 relates explicit judgments and ordinary judgments by erasure and lifting. Finding a decoration can be much more expensive than checking one.

The two certificate formats differ in what can be shared. A tree certificate contains the literal types needed for each comparison. In a compact certificate a later entry may refer to a preceding closed statement and use its product annotation by reference. Balanced and serial representations describe how either format reaches the checker.

## Where the bounds come from

| Location in the extended version | Argument to preserve |
|---|---|
| §2, Theorem 1 | Verify explicit contexts, weaken declared types at variable uses and erase casts. The two paths can have zero steps. |
| §3, Theorem 2 | For tree certificates, charge each comparison to a literal demand of bounded multiplicity. Check substituted lengths before scanning or allocating. This gives linear word time. |
| §4, Theorem 3 | For compact certificates, charge a scan of statement \(S_i\) to each abbreviated use. The bound is \(O(n+\sum_i u_i\lVert S_i\rVert)\subseteq O(mn)\). The MetaMath Zero comparison concerns this upper bound. |
| §5, Theorem 4 | Test substitutions against closed targets. Split the bodies at approximately \(\sqrt n\) and reuse one test per large pair. The compact bound is \(\widetilde O(n^{3/2})\) work and polylogarithmic span. |
| §6, Theorem 5 | Replace indexed reads with partner exchanges. Decode serial bits, pair adjacent roots bottom-up and run the balanced checker. A checker with access only to the head must examine the end marker on valid inputs. |
| §6.2 | A dedicated tree checker takes linear rounds and work in the number of serial bits, including malformed inputs. |
| §6.1 and §7 | The separate square layout accounts for propagation delay on hardware provisioned for a given input length. The interaction count alone gives no estimate of energy use. Section 7 compares the models. |

The main edition uses $n$ for RAM words in §3 and serial bits in §4. On the RAM, $m$ is the longest statement length and $u_i$ counts abbreviated applications of theorem $i$. On an interaction net, $q$ is the number of decoded words. The checker uses $O(n+1)$ rounds and $O((n+1)\log(n+2))$ total interactions, independent of $m$. An accepted family realizes the logarithmic factor in the naming sorts. [Radix construction and proofs](../theories/ExplicitPTS/verification/radix-work.md)

The extended edition uses $n$ for certificate words and $B$ for serial bits. Each word has $w(n)=c\lceil\log_2(n+2)\rceil$ bits with a fixed multiplier $c\geq2$. The end marker contributes no bits. The parallel algorithm in §5 and its interaction-net implementation in §6 give $\widetilde O(B^{3/2})$ work for compact certificates. The serial time lower bound follows from head-only input access and rejection of malformed lengths.

The main paper also gives a word-PRAM implementation of the radix batches. An exclusive prefix sum supplies a distinct destination per record for each stable bit partition. On the same serial bit input this gives linear parallel time and \(O(n\log n)\) total word operations. The array argument is in §4 of the [main paper](Explicit_PTSrk.pdf). The separately mechanized CREW algorithm is in §5 of the [extended edition](Explicit-PTS-rk-extended.pdf).

## What has been exercised

The included test run uses fixed seeds. Its baseline is 298 serial input cases, square layouts through 4,096 lanes, 50,000 inline substitution checks, 60,620 negative and 22,484 positive closed-target comparisons, and 108 batched read cases.

Rocq executes the serial decision on nested theorem uses, a changed target rank, an empty file and a trailing bit. The proof of the physical checker covers all raw streams. The release receipt records the independent kernel check, assumption comparison and PDF badge checks. [Examples](../theories/ExplicitPTS/research/RadixExamples.v) · [End-to-end theorem](../theories/ExplicitPTS/research/RadixPhysicalVerification.v) · [Verification receipt](../theories/ExplicitPTS/verification/receipt.json)

## Sequential implementation

The [checker](checker.lkt) implements the rules for closed certificates, including rigid globals, abbreviated application and marked conversions. The [elaborator](elaborator.lkt) reads the ordinary native subject and classifier and emits one closed entry. [FORMAT.md](FORMAT.md) specifies their shared byte encoding. Reproduce the Kotlin/Wasm agreement, acceptance and rejection tests with `make kernel-test`. The two listings and the updated paper are included.

The [consistency example](examples/consistency.xpr) checks in both runtimes. Independent erasure of this file reproduces the 1,360-byte input in the current normsubst encoding. The 9,289-byte file has no casts. Other tests exercise genuine conversion on both sides, a step inside an annotation, capture avoidance and malformed theorem references. The benchmarks in the paper measure verification only. Both checkers recurse on their runtime call stacks.

### Storage and command-line pipelines

The parameterless JVM entry point `Checker.checkStdIn()` in `pts-rk.explicit` checks the version line, then uses one `Checker` for the declared entries and returns after checking EOF. `Checker.verifyAndRegisterEntry` also accepts in-memory terms and proofs. Its context stores one term reference per live binder, and its statement list retains the closed classifiers of accepted entries. Both programs use one written `Term` datatype and the same proof, path and step types. The elaborator retains `NormalTerm` for normalizing substitution. `Proof.write()` serializes a complete tree. During derivation its `childrenWritten` option lets each rule append its own instruction immediately. The elaborator writes completed subproofs before the rules that combine them, then the literal classifier. Both Wasm modules store records in a linear memory of up to 32,767 pages. XPR7 uses one-byte tags and canonical big-endian naturals with a continuation bit at each power-of-two byte position. Constructor arities delimit ordinary terms. An end instruction closes the proof and a zero flag closes each path. The checker derives binder depth. Both checkers consume stdin sequentially.

With the previous XPR1 format on an Apple M1 Pro with JBR 25 and a 256 MiB heap, a fresh JVM checker instance took 84 µs and allocated 302,624 bytes to read and check the consistency certificate from an in-memory stream. The preceding packed JVM version took 123 µs and allocated 443,240 bytes. Replaying a preloaded instance took 80 µs and allocated 170,952 bytes with term objects, versus 105 µs and zero new bytes with the reusable packed list. These are medians across three warmed JVMs per version and mode, each with 1,500 warm-ups and nine timed batches of 300 checks. Allocation counts come from the benchmark thread. Timing excludes JVM startup.

Both directions of the JVM/Wasm pipeline reproduce the 9,289-byte consistency certificate. The tests cover adjacent 64-bit ranks through 2⁶³−1, exact erasure and malformed full-width fields. Run `make kernel-test` to check the routine fixtures, arena growth, both binary pipelines and rejection of incomplete output.

The [Rocq parallel checker](../theories/ExplicitPTS/PRAMTheorem.v) and [finite interaction-net checker](../theories/ExplicitPTS/PRAMPortInteraction.v) implement Sections 5 and 6 of the extended edition. The existing Python examples exercise routing. A native simulator could measure interaction counts and link occupancy.

### Mutable state in the Kotlin implementations

In `verifyReductionPath`, a fold seeded with `path.start` carries the preceding term. In `readNat`, the decoder accumulates payload bits while advancing to the next power-of-two boundary. Kotlin reads the LF- or CRLF-terminated title with `readln()`, then opens `cert` on standard input for the binary fields.

The elaborator shares the checker’s natural-number decoder for ranks and indices. Its reduction paths retain the final term at `(steps ▸last?)?.result ?: start`. The checker’s binder stack and statement table support indexed access, and the path builder appends each new step.
