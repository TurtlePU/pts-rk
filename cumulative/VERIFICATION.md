# Verification of PTScrk and PTScrk⁺

## Theorem 3 in every finite arity, 14 December 2026

[ArityAudit.classification](../theories/Cumulative/ArityAudit.v) in commit `e1969eecd82e9836c36dc0814dd0edc12b1cac97` checks the same equivalence for all three calculi. The input ranks are independently chosen and each must be at most the output rank. The statement quantifies over one closed annotated term before supplying the tuple of ordinary literals. The polynomial for each zero pattern is fixed before the input values. The binary example uses both an actual product xy and a separate value y on the axis x = 0.

The [verification script](check.sh) names all 30 modules. With Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1 in the [pinned environment](../docs/DirectR-CI.md), run the following from the repository root.

```sh
bash cumulative/check.sh
bash cumulative/build-paper.sh
```

The fresh run in `$TMPDIR/ptsrk-cumulative.AzrDxreI` exited 0. Recursive `rocq check -o` checked 258 libraries and 150 pristine libraries at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. The two context summaries matched byte for byte, SHA-256 `59fe9e287a60ff4a7ba46d7baeea10ed964344aa7a3739de7fb85ff8cabaf1f4`. Both inventories contain the upstream functional extensionality declaration. All 82 individual cumulative reports and the original report were closed. All 11 prototype test groups passed.

The repository CI stage `01-cumulative` names both `FullAudit.vo` and `ArityAudit.vo`. Shell syntax validation and a fresh build of that stage exited 0. With `work` set to the verification directory above, the following command produced 30 cumulative objects and the same 83 closed reports in `ci-stage.log`.

```sh
bash -n tools/ci-check-direct-r.sh
dune build --display=short --no-buffer -j 2 --build-dir "$work/ci" \
  theories/Cumulative/FullAudit.vo theories/Cumulative/ArityAudit.vo > "$work/ci-stage.log" 2>&1
```

The 11-page [paper](PTS-crk.pdf) has SHA-256 `8d2db5350572b70dfe8d14df453811e29d1e039c8bb224fafaee18f35df82679`. The initial build in `$TMPDIR/ptsrk-cumulative-paper.vw59PpB9` exited 1 when the Markdown parser ended the tuple display prematurely. After separating the display from the following paragraph, `$TMPDIR/ptsrk-cumulative-paper.iEjMhtCD` passed the paper build and PDFKit readback. Theorem 3 is on page 5. All 11 links to the formal statements resolve. The embedded ZIP matched the local archive, SHA-256 `fec7ed4a8daad068c8ea58907f196ac88917ff249253b9eb62bcf9aeb0ae01c7`. All 34 members matched their source files, including all 30 proof sources from the fresh Dune build.

The incremental command was `bash tools/check-rocq-dev.sh theories/Cumulative/<unit>.vo`. The log suffixes below refer to `_build/rocq-dev-logs/run.*`. All diagnostics were corrected before fresh verification. No stage timed out.

| Unit | Exit 0 | Exit 1 |
|---|---|---|
| Counts, Effects | srFCjo, gr3WJ4 | |
| Arity | PmiOoC | FXl12M |
| Polynomial | OIQrnl, PHvgqN, oYkFsa | zVK99g |
| FullAudit, Branches | buMyVw, xWxDMa | |
| Many | FVAOG0, KPQOX8 | PPtkRW, gp31GG, PKeHrZ |
| ArityAudit | MJ6jw0 | 7HThB8 |

## Earlier all-sort snapshot, 14 December 2026

The proof sources, prototype and tests are in commit `059cdab7272ea60bd16d8b0f6c0f8898c20bcc94`. The [public statements](../theories/Cumulative/FullAudit.v) use the original annotated terms and typing judgment. They spell out the axiom relation `fun _ _ => True` and the product rule `fun a b c => Nat.max (S a) b <= c`. The [two embeddings](../theories/Cumulative/Rules.v) preserve the term, its classifier and the context. The [comparison](FULL.md) separates preservation of a given proof from preservation of existence of a proof.

| Fresh check | Result |
|---|---|
| Upstream `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e` | 150 libraries, exit 0 |
| Recursive `rocq check -o` with all 26 project modules named | 254 libraries, exit 0 |
| `Print Assumptions` on a fresh build | 70 cumulative reports and one original report, all closed |
| Complete context summaries | Byte-identical, SHA-256 `59fe9e287a60ff4a7ba46d7baeea10ed964344aa7a3739de7fb85ff8cabaf1f4` |
| [Prototype tests](test_checker.py) | All 11 groups passed on the three systems |

Both aggregate library inventories include `Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep`. The individual reports for the exported results are closed. Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1 ran on local sources at repository base `12491a5a0865d3f5a494c0358cfeb36542d36840`. With the [pinned environment](../docs/DirectR-CI.md) active, reproduce from the repository root with the following commands.

```sh
bash cumulative/check.sh
bash cumulative/build-paper.sh
```

At this revision the CI target `theories/Cumulative/FullAudit.vo` covered the original 26 project modules.

[Low](../theories/Cumulative/Low.v) proves reflection of closed inhabitation at ranks zero and one for both weaker systems. [RankTest](../theories/Cumulative/RankTest.v) detects individual sort axioms by closed original rank-two statements. The generalized theorem `Compare.inclusion` quantifies over two sort specifications including every ground axiom. [Spectrum](../theories/Cumulative/Spectrum.v) proves coverage and realization of the classifier families up to β. [Rounds](../theories/Cumulative/Rounds.v) and [Scan](../theories/Cumulative/Scan.v) verify termination, typing, reduction, normality and operation bounds for the original costed functions. `FullAudit.numerical_reflection` states the equivalence of **existence** of a realizer in PTScrk⁺ and PTSrk, for every ordinary Church input rank i and output rank j with i ≤ j.

The [analysis](ALGORITHMS.md) gives a mathematical decision procedure. The complete typing complexity argument, the external simply typed lower bound, refinement of the Python checker and the proposed explicit certificate adaptation are outside the costed Rocq proof. The main paper's model is applied under its original hypotheses. No conclusion about a new internal consistency certificate is drawn from the syntactic proof of emptiness.

The earlier 11-page paper at `9e2d6f2b9` has SHA-256 `cb3692e75554ed46bfd74f10e22047c1532f79e1c0064ab385015d47acdaadd0`. All 11 links to the formal statements resolve. Its attachment matched the source ZIP byte for byte, SHA-256 `d2199cf4919d199b129cbb2ecf0abc47d7751c3e8aefa9d2211fbb4d688eb442`. The ZIP contains the 26 proof modules, Dune stanza, audit script, experimental checker and tests.

### Local run record

The publication run on `cumulative` used `bash cumulative/check.sh` in the pinned environment and `bash cumulative/build-paper.sh` from the repository root. Both exited 0. After the first successful run in `$TMPDIR/ptsrk-cumulative.Oc4nAlR8` and `$TMPDIR/ptsrk-cumulative-paper.TnyJXpYW`, `git diff --cached --check` flagged an extra blank line at the end of `Heads.v` (exit 2). The cleanup changed the source ZIP. The final build logs are in `$TMPDIR/ptsrk-cumulative.5rapX8H7` and `$TMPDIR/ptsrk-cumulative-paper.hwDoDTFk`. PDFKit read back all 11 pages. Theorem 3 in §5.2 now gives the exact classification. The earlier iteration and growth arguments remain in the attached Rocq library, independently of this proof.

Before publication the incremental `bash tools/check-rocq-dev.sh theories/Cumulative/FullAudit.vo` exited 0 in `_build/rocq-dev-logs/run.iVLiDa`. The [fresh script](check.sh) exited 0 in `$TMPDIR/ptsrk-cumulative.yG4MNeF4`. Its build directory is independent of the development cache. The first paper run in `$TMPDIR/ptsrk-cumulative-paper.acAMnN1B` exited 1 on an overfull line. After reflow the build in `$TMPDIR/ptsrk-cumulative-paper.ukqI4NXX` and the subsequent PDFKit readback exited 0. No timeout occurred.

Earlier incremental diagnostics are retained in the following `_build/rocq-dev-logs/run.*` directories. Each invocation used `bash tools/check-rocq-dev.sh theories/Cumulative/<unit>.vo`, exited 1 and was corrected before the final build.

| Unit | Log suffixes | Issue |
|---|---|---|
| Low | 1ZYcFu, f9JeA7, UIqWoH | Weakening, term grouping and conversion |
| RankTest | kIjfkU | Section still open during development |
| Spectrum | kDgw91, 0DR9fF, u41xkN | Induction binders and naming |
| Redexes | C4kOYk, bFIa4L | Shift and renaming lemmas |
| Scan | zyEKVV, QhTZ2Q, KSn7a4 | Binder naming and arithmetic witnesses |

## Earlier product-only snapshot

The following records the previous development. The current files, linked scripts and PDF include the all-sort extension.

On 14 December 2026 the eighteen modules in `PTSrk.Cumulative` passed a fresh build and recursive kernel check with Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. The repository base was `12491a5a0865d3f5a494c0358cfeb36542d36840`. [The exact commands](check.sh) · [Pinned environment](../docs/DirectR-CI.md)

| Check | Result |
|---|---|
| Recursive kernel check from a fresh build of upstream `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e` | 150 libraries, exit 0 |
| Recursive kernel check naming all eighteen cumulative modules | 224 libraries, exit 0 |
| Fresh `Print Assumptions` output | All 41 cumulative reports and the original `Ranks` report printed “Closed under the global context” |
| Comparison of the two complete `rocq check -o` context summaries | Byte-identical, SHA-256 `59fe9e287a60ff4a7ba46d7baeea10ed964344aa7a3739de7fb85ff8cabaf1f4` |
| Python checker tests | All six test groups passed, including both systems on the closed separation example |

The aggregate inventory of loaded libraries includes the standard library's dependent functional extensionality in both runs. The individual assumption reports above concern the exported theorems themselves. The public ascriptions independently spell out the cumulative sort specification and require normalization, emptiness at every rank, and separation on the original annotated terms and typing judgment. [Public ascriptions](../theories/Cumulative/Audit.v) · [Executable cases](test_checker.py)

The four numerical ascriptions use closed terms, the explicit Church type, the original β-conversion relation and every literal input. `classification` checks both directions for each sort specification. `rank_gain` checks constancy for every i < j, including at zero. `lower_bounds` checks strict descent for remainder by two, quotient by two and ⌈log₂(n+1)⌉. `upper_bounds` supplies original typed programs at one rank of descent for the first two functions. The proof uses qualitative normalization. [Upper restriction](../theories/Cumulative/Polynomial.v) · [Converse](../theories/Cumulative/ExactRank.v) · [Concrete exclusions](../theories/Cumulative/RankLimits.v) · [One-rank programs](../theories/Cumulative/TwoSlots.v)

The Church iteration module checks literal typing and β-evaluation for every numeral and checks the iterator application in each PTS. The arithmetic module checks the tetration comparison, domination of each power and the closed formula for every positive iterate of the quasipolynomial example. The inference from these facts to a numerical nonrepresentability theorem uses the fixed-degree normalization bound. The fixed-degree bound was a mathematical proof sketch at this stage. [Church iteration](../theories/Cumulative/ChurchIteration.v) · [Arithmetic control](../theories/Cumulative/GrowthControl.v)

To reproduce the check from the repository root, run `bash cumulative/check.sh` with the pinned tools on `PATH`. Its first line identifies the fresh directory containing both build logs, both kernel logs and both context summaries. The checks cover the qualitative theorems and the executable examples. In this earlier snapshot, symbolic inference correctness, quantitative normalization and the simply typed fragment argument were presented in prose. [Scope of the results](README.md) · [Algorithm analysis](ALGORITHMS.md)

The earlier ten-page paper was built with the original manuscript's class and preamble. The PDF attachment matched the source ZIP byte for byte and all eight links to the verification section resolved. That earlier PDF had SHA-256 `5ca5ca958f00e1daca5ec6f3c85fb91a5bd457a7bd1ef26be8767007f73327be`. [Build and readback](build-paper.sh)

The local audit logs are in `$TMPDIR/ptsrk-cumulative.1wdm8Iwa` (exit 0). The paper build in `$TMPDIR/ptsrk-cumulative-paper.nRAy8jBX` exited 1 on an overfull line. After reflow the build in `$TMPDIR/ptsrk-cumulative-paper.kYAJmm13` passed, but PDFKit revealed two unrendered formulas. The corrected build and PDFKit readback in `$TMPDIR/ptsrk-cumulative-paper.6CmIvBTD` both exited 0.
