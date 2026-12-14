# Safe recursor investigation

No existing formalization source was edited and no public module was added.
These isolated probes investigate, but do not implement, a full interpretation
of `Combinatory.agda` into `NormalizedNaturalModel`.

## Outcome and exact boundary

The final 64-line positive control passes a fresh safe check, including its
complete import closure: **2026-10-24 07:09:22–07:13:26 UTC, exit 0, no
warnings**. It contains a length recursor on the ACTUAL literal QIIRT context
HIT, including its set constructor. Separately, it interprets a deliberately
minimal point-only universe/El signature in the ACTUAL native normal model,
for arbitrary native contexts, with computed-type coherence and two stored-
code `refl` tests. This minimal signature is not the full source QIIRT.

The negative controls isolate a termination-checking obstruction in the
tested formulations before full quantified/path semantics enters:

- Attempt 11 adds only identity-substitution point constructors to the
  universe/El source. It has NO quotient path constructors. Its generalized
  `recType t : tyOf t = X -> tyOf (recTm t) = recRanked X` still fails because
  using `recType t refl` introduces the synthesized recursive call
  `recRanked (Source.tyOf t)`. All model operations and their typing laws are
  the previously proved native normal-model operations.
- Attempts 12–13 bundle a term with its computed-type proof. Inlining the
  ranked-pair map narrows the failure to the single call
  `recTy (snd (Source.tyOf t))` in the dependent result type. Ordinary Sigma
  bundling therefore does not resolve this tested cycle.
- Attempt 14 bundles a universal guard translator instead. It removes that
  displayed synthesized-type call but fails while interpreting its future
  arbitrary guard. This is not a successful alternative eliminator.
- Earlier attempts also test explicit interval-lambda calls instead of
  higher-order `cong`, an identity-guard-rewriting formulation, and the safe
  setting `--termination-depth=5`. None of those completed negative tests
  passes. Some earlier failures have secondary boundary errors after the
  termination error; the point-only controls avoid that confounding issue.

These observations are NOT an impossibility theorem for a safe recursor,
nor a proof that every presentation of the minimal signature fails. They do
not justify adding `TERMINATING`, changing the original PTS, assuming the
interpretation theorem, or promoting the probe to the principal source.
A displayed relational graph that avoids evaluating the recursive type
interpreter at a synthesized source type remains a possible next design;
its totality/functionality and all literal path equations would themselves
need safe proofs. No such graph theorem is established here.

Read-only inspection also covered the cited paper's existing generic SC and
SC+El+Pi+B recursion implementations, at commit
`8db08306287333067b2749f95f8ad3ba7a0e14d1`. Their termination override was not
imported or used. The tests below are independently written local probes.

## Reproduction and evidence

Toolchain: Agda `2.8.0-3d04bac`, Cubical v0.9 at
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. All checker calls use `--safe`.
The exact expanded command, UTC times, numeric exit, source snapshot, source
manifest and untrimmed compiler log are retained for EVERY attempt.

The archived driver was called with the attempt number; attempts 01–15
defaulted to incremental checking using the previously safe-checked
87-module checkpoint's dependency interfaces:

```sh
bash /tmp/pts-rk-safe-recursor.6qgBKH/check.sh NN
bash /tmp/pts-rk-safe-recursor.6qgBKH/check.sh 07 incremental 5
bash /tmp/pts-rk-safe-recursor.6qgBKH/check.sh 16 fresh
```

The second command replaces the first for attempt 07. It was deliberately
interrupted during a dependency rebuild; `07/INTERRUPTION.md` records the
exact process and reason. Attempt 09 repeats the depth setting locally in
the probe rather than globally. The final fresh check uses
`--ignore-interfaces` and isolated copied source/configuration/data paths.
No unchecked interface supplies the fresh result.

| Attempt | Start UTC | Finish UTC | Exit | Result |
| --- | --- | --- | --- | --- |
| 01 | 06:57:03 | 06:57:06 | 42 | Setup: wrong local-module alias/import |
| 02 | 06:57:21 | 06:57:24 | 42 | Source `tyOf`/boundary formulation |
| 03 | 06:57:40 | 06:57:47 | 42 | Higher-cell endpoint type error |
| 04 | 06:57:56 | 06:58:02 | 42 | Specialized coherence termination failure |
| 05 | 06:58:42 | 06:58:49 | 42 | Generalized coherence termination failure |
| 06 | 07:00:06 | 07:00:13 | 42 | Explicit interval-lambda variant fails |
| 07 | 07:00:28 | 07:01:51 | 143 | Deliberately interrupted dependency rebuild |
| 08 | 07:01:17 | 07:01:41 | 42 | Rewritten identity guard still fails |
| 09 | 07:02:38 | 07:02:46 | 42 | Local termination depth 5 still fails |
| 10 | 07:04:08 | 07:04:11 | 0 | Universe/El-only positive control |
| 11 | 07:04:28 | 07:04:35 | 42 | Point-only substitution control fails |
| 12 | 07:04:54 | 07:05:01 | 42 | Computed-type Sigma bundle fails |
| 13 | 07:05:18 | 07:05:25 | 42 | Inlined Sigma bundle fails at synthesized type |
| 14 | 07:05:56 | 07:06:04 | 42 | Universal guard bundle fails |
| 15 | 07:09:08 | 07:09:11 | 0 | Final positive controls, incremental |
| 16 | 07:09:22 | 07:13:26 | 0 | Final positive controls, fresh |

All times are on 2026-10-24. The final positive source hash is
`f78e90aa0b55511b027352b9b0356062efa630ef3042e52550699197e2d6d21f`;
the frozen snapshot was compared byte-for-byte with the source after checking.
No source trees or interface/compiler caches are archived. Failed snapshots
are evidence only and are not part of the public Agda aggregate.
