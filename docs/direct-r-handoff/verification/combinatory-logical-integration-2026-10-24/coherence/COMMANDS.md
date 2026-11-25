# Native normal-model product and application coherence

The new `NormalizedModelCoherence.agda` is checked using Agda
`2.8.0-3d04bac` and Cubical v0.9 at commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. The final source has 184 lines and
SHA-256 `9a9229cc99e66b845f1002bfb81a33bfe0a68ee5f76f6fcc70bbf6326ed1d50d`.

## Checked scope

`ranked-code-injective` reconstructs a ranked normal type from its raw code,
using the ORIGINAL PTS sorting-rank uniqueness theorem. Dependent
`Parameters` packages a ranked domain and a ranked codomain over its actual
extension. `product-code-injective` reconstructs these parameters from a
normal product code, including both hidden component ranks; injectivity of
`max` is not assumed.

The semantic `Ap` certificate consists of these parameters and equality
guards on computed function and argument types. `ap-isProp` proves that it
is a proposition. `runAp-independent` and `apTy-independent` establish
equality of the full normal term/type objects for arbitrary certificates,
not just equality of their code projections. The primitive identity-
substituted argument guard is converted both ways. `ap-type`, `runAp-typed`,
`runAp-sound`, and `apTy-sound` establish computed typing, ORIGINAL typing,
and ORIGINAL beta-equivalence of application and its dependent result type.

These are theorems of the native normal model. They do not supply a recursor
from the independent literal QIIRT, prove its product injectivity or source
adequacy, construct a binder-free evaluator, or internalize bounded fragment
soundness. No old Agda module was edited by this worker.

## Exact checks

The archived `CHECK.sh` was executed as follows:

```sh
bash /tmp/pts-rk-normal-coherence.ADtrOf/check.sh 01 incremental
bash /tmp/pts-rk-normal-coherence.ADtrOf/check.sh 02 incremental
bash /tmp/pts-rk-normal-coherence.ADtrOf/check.sh 03
```

Each attempt has its byte-exact source snapshot, untrimmed compiler log,
expanded compiler command, source-hash manifest, UTC start/end times, and
numeric exit status. Separate copied source/configuration/data directories
were used. Incremental checks reused previously safe-checked interfaces
from `/tmp/pts-rk-normal-model.I0cOdE/check-24/source/`; the final check used
`--ignore-interfaces` and rebuilt its entire import closure.

| Attempt | UTC start | UTC finish | Mode | Exit |
| --- | --- | --- | --- | --- |
| 01 | 2026-10-24 06:31:49 | 2026-10-24 06:31:52 | Safe incremental; core coherence | 0 |
| 02 | 2026-10-24 06:34:31 | 2026-10-24 06:34:38 | Safe incremental; final source | 0 |
| 03 | 2026-10-24 06:34:43 | 2026-10-24 06:38:40 | Safe fresh; final source | 0 |

All three attempts passed without warnings. There were no failed, interrupted,
or timed-out compilation attempts. The final snapshot was compared byte-for-
byte with the working source, and `final-source.sha256` was checked after
compilation. No copied source trees, interface caches, or compiler data caches
are included in this archive.
