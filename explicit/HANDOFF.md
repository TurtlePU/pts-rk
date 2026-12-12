# Development handoff

The 12 December 2026 draft of **Explicit PTS-rk** is a research manuscript with partial executable tests. The main open implementation task is an end-to-end verifier. No proof assistant development, executable certificate checker or interaction-net runtime is included.

## What the checker is meant to decide

In the [original PTS-rk](https://arxiv.org/abs/2610.25085), checking an ordinary judgment can require deciding β-convertibility. The draft asks the producer to give explicit annotations and, at each cast, two lists of marked single β-contractions ending at a common reduct. The checker verifies those contractions and the equality of the endpoints. Theorem 1 relates explicit judgments and ordinary judgments by erasure and lifting. Finding a decoration can be much more expensive than checking one.

The two certificate formats differ in what can be shared. A tree certificate contains the literal types needed for each comparison. In a compact theorem file a later entry may refer to a preceding closed statement and use its product annotation by reference. Balanced and serial representations describe how either format reaches the checker.

## Where the bounds come from

| Manuscript location | Argument to preserve |
|---|---|
| §2, Theorem 1 | Verify explicit contexts, weaken declared types at variable uses and erase casts. The two paths can have zero steps. |
| §3, Theorem 2 | For tree certificates, charge each comparison to a literal demand of bounded multiplicity. Check substituted lengths before scanning or allocating. This gives linear word time. |
| §4, Theorem 3 | For compact files, charge a scan of statement \(S_i\) to each abbreviated use. The bound is \(O(n+\sum_i u_i\lVert S_i\rVert)\subseteq O(mn)\). The MetaMath Zero comparison concerns this upper bound. |
| §5, Theorem 4 | Test substitutions against closed targets. Split the bodies at approximately \(\sqrt n\) and reuse one test per large pair. The compact bound is \(\widetilde O(n^{3/2})\) work and polylogarithmic span. |
| §6, Theorem 5 | Replace indexed reads with partner exchanges. Decode serial bits, pair adjacent roots bottom-up and run the balanced checker. A checker with access only to the head must examine the end marker on valid inputs. |
| §6.1 and §7 | The separate square layout accounts for propagation delay on hardware provisioned for a given input length. The interaction count alone gives no estimate of energy use. Section 7 compares the models. |

Here \(n\) counts certificate words including proofs and statements, \(m\) is the maximum statement length with a minimum of one, and \(u_i\) counts abbreviated applications of theorem \(i\). For the serial stream \(w(n)=c\lceil\log_2(n+2)\rceil\) with fixed integer \(c\ge2\) large enough for the encoding. The bit count \(B=n\,w(n)\) excludes the final marker. The paper claims optimal \(\Theta(B)\) parallel time on valid serial inputs and \(\widetilde O(B^{3/2})\) work for compact files. The lower bound relies on the unindexed single-head interface and rejection of malformed lengths.

## What has been exercised

The included test run uses fixed seeds. Its baseline is 298 serial input cases, square layouts through 4,096 lanes, 50,000 inline substitution checks, 60,620 negative and 22,484 positive closed-target comparisons, and 108 batched read cases. The native source parser counts 5 theorems, 26 displays, 23 cross-references and 13 citation occurrences. Counts can change as the paper develops.

The tests use Python lists and trees to compare individual algorithms against simple reference operations. The routing checks model values at the leaves. They do not execute the active-pair rules. The paper contains mathematical arguments for the complexity bounds. They have not been mechanically verified.

## Possible next steps

1. **Build a reference checker for §2.** Use zero-based de Bruijn indices and exact syntactic equality. Start with the worked cast under a binder. Test corrupted marks, mismatched endpoints, variable capture and a missing cast when the function type only reduces to a product.
2. **Specify a concrete encoding.** Fix the tag map, field order, width constant and endianness. Test a round trip, bad offsets, truncated data, extra bits and a forward theorem reference. The current framing tests cover the outer word layout only.
3. **Test complexity claims against an independent implementation.** Compare a simple checker with streamed substitution and closed-domain reuse. Instrument the nested uses from §4.1. Count comparisons and allocations separately.
4. **Audit the net implementation assumptions.** Make the control, erasure, joining and routing rules executable. Count interactions and parallel rounds separately. For the finite-speed variant also count link occupancy and signal travel.

A useful first Codex task is to implement the reference checker and regression tests in a separate module while leaving the manuscript unchanged. The later tasks can then use it as an oracle.
