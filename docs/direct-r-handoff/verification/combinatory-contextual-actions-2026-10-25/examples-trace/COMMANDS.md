# Independent example-localization traces

These bounded diagnostic checks copied the examples into independent
source/cache/configuration trees. Attempts01–08 copied the live candidate;
attempt09 tested the explicitly described scratch-only variant. They did not
edit live Agda files or interfere
with the root's ordinary compiler processes. Both used the pinned safe compiler,
the already accepted 431-line contextual core interface, and the dependency
interfaces copied from root examples attempt01. Attempts01–05 used core hash
`c9be0e204c34d66b3d73826f74c987c30cd576d15f9de95395c39995eee5d209`.

1. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh`
   copied the 150-line examples, SHA256
   `5ca9e22451a5714f0dbf784c17fbae36ed0695c6e55328db758b9a9ad8d8bc06`.
   It timed out after 90 seconds, exit124, 2026-10-25
   15:31:31–15:33:01 UTC. Last highlights reached the old
   `left-unit-coherence` signature and its `refl` body at line93, not the new
   examples beginning at line112. The signature directly named
   `NS.identity-left`.
2. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 02`
   copied the revised 148-line examples, SHA256
   `b9c4ed2b01d4e281c1633295e5de35e284cf85510fa8726309567c501d5c388f`.
   It also timed out after 90 seconds, exit124, 15:33:15–15:34:45 UTC.
   The last highlights reached the same old left-unit signature and its
   `refl` body, now line92. Its right-hand side used
   `Composition.left native`; this spelling alone did not remove the delay.
3. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 03`
   copied the 157-line examples, SHA256
   `402cd595d30ecf6a6767afe63bcb1acdfd71a3e432c6c1598e3441ee59918187`.
   Category coherence was now proved generically over `Composition` and
   reexported at the actual native instance. This cleared the category block.
   The trace timed out after 90 seconds, exit124, 15:35:21–15:36:51 UTC,
   at the retained `first-projection-coherence` signature and its `refl`
   body at line118. There was again no successful-check or error report.
4. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 04`
   copied the 155-line examples, SHA256
   `89074c2a9fe727ed3a8723c49b703b93fec9e2623962323d5629d73060534482`.
   All path-coherence tests were checked under a generic `Coherence` module
   and reexported at the concrete native instance. The trace timed out after
   90 seconds, exit124, 15:37:55–15:39:25 UTC. Last highlights again reached
   the first-projection signature and its `refl` body, now line114; no
   successful-check or error report occurred. A read-only `cmp` confirmed
   that the first 80 lines, containing the eleven original concrete code
   tests, were byte-identical to fresh106. All retained coherence statements
   and new arbitrary-guard/dependent beta examples remained present.
5. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 05`
   copied the 155-line examples with explicit source context/rank arguments
   on the functions passed to `cong`, SHA256
   `31bb0c4d968ea12223a1e48d5c912e5876379c2bdcabaa73cf15c51841ea83f4`.
   It timed out after 90 seconds, exit124, 15:40:42–15:42:12 UTC, at the
   first-projection signature and `refl` body, still line114. No successful
   check or error was reported.
6. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 06`
   additionally copied and safely rechecked the root's 438-line core, hash
   `ed2d18816a452dfc70e0aa11fb7f8bb06ab6eda067710f98839a3bf3c1bdf33f`.
   The examples hash was
   `f794664f02cff5028287c9963b08ef514799bbb9592445b9a71683aac85d019f`.
   The core added an independently proved opaque alias of native beta-fst,
   shared with its interpretation and the example. This cleared the
   first-projection test. The trace then timed out after 90 seconds, exit124,
   15:42:58–15:44:28 UTC, at `type-unit-coherence`'s `refl` body, line118.
   The entire examples module was not accepted before the cap; no Agda error
   was reported.
7. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 07`
   copied and safely rechecked the root's 443-line core, hash
   `2ccbec207c094b2db15f8d6e78a8a3c62ae992b4bd98a3dbae7133037bb70d68`.
   The examples hash was
   `d0ea1eb7c778e25487e6eebcb9424773cd7079b8d1d3e900ceb4a4e061f0afa2`.
   The core additionally shared a proved opaque alias of `M.ty-id` between
   its graph, its chosen interpreted path, and the examples. The trace reached
   `SecondProjection.native-path-computes`' signature at line131 before its
   90-second timeout, exit124, 15:45:25–15:46:55 UTC. No error was reported.
   The budget included recompilation of the changed core and the retained
   concrete examples, so this last range is not evidence that this new
   signature is itself stalled. The next replay was requested with this
   accepted core interface cached and a longer diagnostic cap, without any
   further source edits.
8. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 08`
   replayed exactly the same 443-line core and 155-line examples as attempt07,
   using the core interface successfully generated in attempt07. This time
   core recompilation did not consume the budget. It timed out after 180
   seconds, exit124, 15:48:14–15:51:14 UTC. The last range was again the
   `SecondProjection.native-path-computes` signature at line131. No successful
   check or error was reported. The parent continued its ordinary check
   independently; this replay did not stop that process.
9. `bash /tmp/pts-rk-examples-trace.aTRwgL/CHECK.sh 09`
   checked a scratch-only variant of attempt08, using the same accepted core
   interface and 180-second cap. Only the two new native/derived path
   computation tests were restated pointwise at an arbitrary interval argument;
   their proofs remain `refl`. An `Interval` import alias avoids confusion
   with the existing `I` module alias. All five old path-coherence tests,
   arbitrary-guard source type-path computation, dependent beta/type examples,
   and associativity tests were retained. The 157-line checked target hash is
   `24037165761885e253080c9075cd66574267b44c9ea54e20cd8353c040af9713`.
   PASS, exit0, 15:51:56–15:52:43 UTC (47 seconds). The interaction protocol
   explicitly reports `checked: true` and empty errors, warnings, visible
   goals, and invisible goals. The recorded `live-target.sha256` is provenance
   for the live unmodified 155-line input; the actual checked scratch variant
   is preserved by `target.agda` and `sources.sha256`.

Attempts01–08 reported neither successful checking nor an Agda error before
their timeouts. Attempt09 is a successful whole-module safe check.
The observations localize progress to retained path-coherence examples;
they do not establish mathematical impossibility or identify an internal
compiler phase. The concrete native instance may unfold during endpoint
comparison. The generic category factoring progressed farther in attempt03.
Attempts04–05 show that generic factoring and explicit `cong` indices alone
did not complete the first-projection test within the cap. Attempt06 confirms
progress after the root added a shared opaque proof adapter, analogous to the
already accepted second-projection adapter. The adapter is proved from the
existing native theorem; no target theorem is assumed. The new `refl` test
checks computation to the opaque adapter, not external definitional unfolding
to the original proof object. The same proof-object transparency caveat applies
to the shared type-unit adapter introduced for attempt07. Both adapter bodies
are the original native proofs; the native endpoint laws and all term/type
point computations are unchanged. The pointwise tests in attempt09 check the
same native path computation at every interval argument, avoiding the costly
whole-path endpoint comparison. They do not supply or assume an interpretation
theorem. The parent subsequently integrated the exact accepted proof bodies,
moving only the Interval import below the original concrete-code prefix to
preserve its first 80 lines byte-for-byte; acceptance of that final import-order
variant and the fresh aggregate is recorded separately by the parent.

Each attempt preserves the exact command, interaction input, driver version,
UTC times/status, live-target and copied-source hashes, unmodified target,
compressed source-only snapshot, compressed JSON log, and last-range report.
`RANGES.rb` uses the compiler's one-based Unicode character ranges.
No interfaces or primitive-library/configuration caches are archived. The
source snapshots retain these diagnostic candidates even if the live examples
subsequently change.

`ARCHIVE.sh` packages the original scratch evidence and refuses to overwrite
attempt directories. `shasum -a 256 -c archive.sha256` checks this archive.
