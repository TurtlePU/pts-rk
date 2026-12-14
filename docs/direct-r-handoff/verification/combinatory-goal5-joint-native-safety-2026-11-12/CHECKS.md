# Commands, results and scope

Fresh acceptance covers the eight new modules and their complete dependency
closure. It is not a full repository CI run. All prior proof files, the
pinned driver, Git HEAD, index and staged bytes are preserved. No commit or
push was performed. The independent workspace avoids pre-existing duplicate
archived Dune packages without modifying the repository build rules.

There are 224 explicit public-declaration reports and
331 total closed reports, over 67 canonical
sources and 68 objects (including the generated assumption audit).
Complete recursive VM kernel validation has the same context summary as
fresh pristine 723cf2e: inherited functional extensionality only; no unsafe
fixpoints, positivity assumptions or type-in-type. Every final-stage process
completion was retrieved before acceptance.

| Stage | Exit | Elapsed seconds | Exact command and receipt |
| --- | ---: | ---: | --- |
| fresh | 0 | 6649.764841 | [command](acceptance/fresh.command.json), [receipt](acceptance/fresh.tool-completion.json) |
| kernel | 0 | 5498.497676 | [command](acceptance/kernel.command.json), [receipt](acceptance/kernel.tool-completion.json) |
| pristine-build | 0 | 4.270025 | [command](acceptance/pristine-build.command.json), [receipt](acceptance/pristine-build.tool-completion.json) |
| pristine-kernel | 0 | 7.340419 | [command](acceptance/pristine-kernel.command.json), [receipt](acceptance/pristine-kernel.tool-completion.json) |

The [source map](acceptance/source-map.json), [declaration list](acceptance/declarations.json),
[compiled source/object maps](acceptance/compiled-objects.json) and
[pristine hashes](acceptance/pristine-hashes.json) identify the exact inputs.
The snapshot was source-only: zero cached objects. It was frozen while the
last three independent focused calculations finished; final acceptance also
requires every selected focused result and completion receipt to pass.
See [feedback at snapshot](acceptance/feedback-at-snapshot.json).

The reproducible driver commands were:

```sh
python3 _build/native-checkpoint1-20261112/prepare-acceptance.py
python3 _build/native-checkpoint1-20261112/run-acceptance.py fresh
python3 _build/native-checkpoint1-20261112/run-acceptance.py kernel
python3 _build/native-checkpoint1-20261112/run-acceptance.py pristine-build
python3 _build/native-checkpoint1-20261112/run-acceptance.py pristine-kernel
```

The runners retain launch, process completion and exact tool-retrieval output.
Successful warm checks are feedback, not fresh assumption evidence. Warm
dependencies were hash-checked against accepted source/object pairs; the fresh
audit rebuilt them. Runner versions and dependency maps are retained.

| Focused attempt | Exit | Seconds | Result |
| --- | ---: | ---: | --- |
| appvalid01 | 1 | 1.367252 | [result](feedback/appvalid01/result.json) |
| appvalid02 | 0 | 1.034387 | [result](feedback/appvalid02/result.json) |
| boundary01 | 1 | 0.409895 | [result](feedback/boundary01/result.json) |
| boundary02 | 1 | 0.373568 | [result](feedback/boundary02/result.json) |
| boundary03 | 1 | 0.402551 | [result](feedback/boundary03/result.json) |
| boundary04 | 1 | 0.238444 | [result](feedback/boundary04/result.json) |
| boundary05 | 0 | 0.614735 | [result](feedback/boundary05/result.json) |
| constructors01 | 0 | 1970.793035 | [result](feedback/constructors01/result.json) |
| endpoints01 | 0 | 2985.144478 | [result](feedback/endpoints01/result.json) |
| generation01 | 1 | 0.407317 | [result](feedback/generation01/result.json) |
| generation02 | 0 | 48.164987 | [result](feedback/generation02/result.json) |
| history01 | 0 | 40.541759 | [result](feedback/history01/result.json) |
| joint01 | 124 | 180.152317 | [result](feedback/joint01/result.json) |
| joint02 | 124 | 1200.106284 | [result](feedback/joint02/result.json) |
| joint03 | 130 | not recorded | [result](feedback/joint03/result.json) |
| joint04 | 1 | 2227.862243 | [result](feedback/joint04/result.json) |
| preservation01 | 0 | 1430.055378 | [result](feedback/preservation01/result.json) |
| signature01 | 0 | 788.768867 | [result](feedback/signature01/result.json) |

joint01 and joint02 timed out in unchanged dependencies before reaching the
candidate. joint03 was deliberately interrupted during constructor checking;
its actual interruption receipt is retained, but its exact process-completion
timestamp was not recorded. joint04 passed generic constructor typing, then
failed a closing-template equality. The final signature proves the explicit
filling equalities before its expensive checks, and the closed specialization
now passes. Parse, elaboration and missing-import failures remain in the log.
No unexplained retrieval gap is attributed to compilation.

The earlier boundary01/boundary03 receipts retain the actual chunk and exit
with an explicit limitation: the complete tool-response object was not
serialized. Their full process logs and exact later successful receipts are
retained. This limitation does not apply to the four final acceptance stages.
The snapshot-preparation metadata also records a corrected compatibility
error reading an older feedback command format; no proof compiler ran in that
failed preparation.

**Mathematical scope:** joint constructors, checking endpoints, conditional
U4 preservation and checking-certificate generation are verified. The uniform
admission counterexample specializes the earlier semantic obstruction to
the actual workers and checker; it is an external Rocq theorem. It
rejects normalization-only admission, not original-source
admission or goal 5 in general. Native source-sensitive admission, complete
transition/resource integration and checkpoint 1 remain open. The new history
signature has no standard all-stage realization theorem yet. See
[the admission analysis](ADMISSION-ANALYSIS.md) and [remaining checkpoints](NEXT.md).
