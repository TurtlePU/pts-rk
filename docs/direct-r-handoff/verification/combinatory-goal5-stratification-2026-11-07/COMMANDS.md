# Positive normalization construction: commands and evidence

**Accepted:** 107 requested public declaration reports are closed, among 135 total closed reports. A source-only fresh build compiled the exact 36-source closure and 37 objects; complete recursive VM checking passed. The inventory equals a freshly built and recursively checked pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e` byte-for-byte: inherited `functional_extensionality_dep` only, with no type-in-type, unsafe fixpoints or assumed positivity. See [final evidence](acceptance/final.json), [public reports](acceptance/public-reports.json), [kernel inventory](acceptance/inventory.txt), and [strict preservation release](acceptance/release-final.json).

The six modules implement finite positive normalization certificates, all-grade stratified substitution/application, a computable formation-rank budget, and an actual producer for arbitrary accepted original six-rule source certificates in well-formed contexts. The raw interface computes an accepted output without adding a normalization certificate to its source input; it also proves external raw Bottom rejection. These proofs do not invoke the original normalization theorem. Native PTS realization, resource bounds, and the interpreted internal consistency proof remain open.

| Final module | Explicit declarations |
| --- | ---: |
| [PositiveNormalizationCertificates](../../../../theories/self_consistency/PositiveNormalizationCertificates.v) | 32 |
| [PositiveNormalizationStratified](../../../../theories/self_consistency/PositiveNormalizationStratified.v) | 34 |
| [PositiveNormalizationSourceCoverage](../../../../theories/self_consistency/PositiveNormalizationSourceCoverage.v) | 8 |
| [PositiveNormalizationEvaluation](../../../../theories/self_consistency/PositiveNormalizationEvaluation.v) | 7 |
| [PositiveNormalizationSerialization](../../../../theories/self_consistency/PositiveNormalizationSerialization.v) | 16 |
| [PositiveNormalizationSourceInterface](../../../../theories/self_consistency/PositiveNormalizationSourceInterface.v) | 10 |

Original annotated terms, typing rules and library namespaces are unchanged. Full recursive checking includes generated eliminators and all actual dependencies; the 107 count is the independently inventoried explicit public API. [Independent inventory](worker-feedback/review/final-six-independent-inventory.json) and [mathematical review](worker-feedback/review/all-rank-source-mathematical-review.json) are retained.

## Fresh acceptance

Pinned versions: Rocq core/runtime 9.2.0 (banner 9.2), OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2, Stdlib 9.1.0. [Exact outputs](acceptance/versions.log). The build uses an absolute fresh Dune directory, two jobs, 1,200-second fresh/kernel limits and 600-second pristine limits. Both initial snapshots contained zero compiled objects.

The reviewed sequence was:

```sh
python3 _build/resource-stratification-20261107/audit-runner/discover.py --reviewed-candidate-list
python3 _build/resource-stratification-20261107/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-stratification-20261107/audit-runner/prepare.py
python3 _build/resource-stratification-20261107/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-stratification-20261107/audit-runner/run.py fresh
python3 _build/resource-stratification-20261107/audit-runner/run.py pristine-build
python3 _build/resource-stratification-20261107/audit-runner/retrieve.py fresh
python3 _build/resource-stratification-20261107/audit-runner/retrieve.py pristine-build
python3 _build/resource-stratification-20261107/audit-runner/run.py kernel
python3 _build/resource-stratification-20261107/audit-runner/run.py pristine-kernel
python3 _build/resource-stratification-20261107/audit-runner/retrieve.py kernel
python3 _build/resource-stratification-20261107/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-stratification-20261107/release.py finalize
python3 _build/resource-stratification-20261107/release.py archive
```

Independent fresh and pristine builds ran concurrently; each actual tool completion was retrieved before its dependent kernel stage. Process completion and retrieval are recorded separately. These sealed stage directories are immutable evidence, not locations for another run.

| Stage | Seconds | Exit | Session | Actual retrieval chunk |
| --- | ---: | ---: | ---: | --- |
| [fresh](acceptance/fresh.command.json) | 11.165847 | 0 | 81089 | `7de823` |
| [kernel](acceptance/kernel.command.json) | 11.824969 | 0 | 27167 | `085c2a` |
| [pristine-build](acceptance/pristine-build.command.json) | 3.202136 | 0 | 92415 | `67ece3` |
| [pristine-kernel](acceptance/pristine-kernel.command.json) | 6.404654 | 0 | 10635 | `3fdae2` |

Exact compiler/kernel arguments, start/completion times, source/object hashes and poststage observations are in the linked commands and corresponding result files. [Actual tool receipts](acceptance/actual-tool-retrievals.json) confirm all four exits; no checker remains active.

## Focused development and consolidation

All **25 attempts** are retained: 11 passes and 14 failures. Twenty-four launched a proof compiler; the first interface attempt failed during preparation because prerequisite cache paths were misspelled. There were no focused timeouts. The [attempt inventory](worker-feedback/attempts.json), [actual retrieval inventory](worker-feedback/tool-retrieval-inventory.json), and [800-artifact feedback manifest](worker-feedback/manifest.json) preserve each result and source/script version.

| Worker | Attempt | Compiler | Exit | Seconds |
| --- | --- | --- | ---: | ---: |
| positive-base | [01](worker-feedback/positive-base/checks/01/result.json) | yes | 1 | 0.177875 |
| positive-base | [02](worker-feedback/positive-base/checks/02/result.json) | yes | 1 | 0.251138 |
| positive-base | [03](worker-feedback/positive-base/checks/03/result.json) | yes | 1 | 0.269672 |
| positive-base | [04](worker-feedback/positive-base/checks/04/result.json) | yes | 0 | 0.268263 |
| positive-substitution0 | [01](worker-feedback/positive-substitution0/checks/01/result.json) | yes | 1 | 0.230453 |
| positive-substitution0 | [02](worker-feedback/positive-substitution0/checks/02/result.json) | yes | 1 | 0.242987 |
| positive-substitution0 | [03](worker-feedback/positive-substitution0/checks/03/result.json) | yes | 1 | 0.291140 |
| positive-substitution0 | [04](worker-feedback/positive-substitution0/checks/04/result.json) | yes | 1 | 0.286434 |
| positive-substitution0 | [05](worker-feedback/positive-substitution0/checks/05/result.json) | yes | 1 | 0.280820 |
| positive-substitution0 | [06](worker-feedback/positive-substitution0/checks/06/result.json) | yes | 1 | 0.298707 |
| positive-substitution0 | [07](worker-feedback/positive-substitution0/checks/07/result.json) | yes | 1 | 0.337619 |
| positive-substitution0 | [08](worker-feedback/positive-substitution0/checks/08/result.json) | yes | 0 | 0.542693 |
| positive-application1 | [01](worker-feedback/positive-application1/checks/01/result.json) | yes | 1 | 0.234482 |
| positive-application1 | [02](worker-feedback/positive-application1/checks/02/result.json) | yes | 1 | 0.246255 |
| positive-application1 | [03](worker-feedback/positive-application1/checks/03/result.json) | yes | 0 | 0.676911 |
| positive-evaluation | [focused01](worker-feedback/positive-evaluation/checks/focused01/result.json) | yes | 1 | 0.252877 |
| positive-evaluation | [focused02](worker-feedback/positive-evaluation/checks/focused02/result.json) | yes | 0 | 0.296380 |
| positive-serialization | [focused01](worker-feedback/positive-serialization/checks/focused01/result.json) | yes | 0 | 0.254289 |
| positive-stratified | [01](worker-feedback/positive-stratified/checks/01/result.json) | yes | 0 | 1.115314 |
| positive-source | [01](worker-feedback/positive-source/checks/01/result.json) | yes | 0 | 0.759382 |
| positive-interface | [01](worker-feedback/positive-interface/checks/01/result.json) | no | 1 | — |
| positive-interface | [02](worker-feedback/positive-interface/checks/02/result.json) | yes | 0 | 0.897946 |
| warm-bounds | [01](worker-feedback/warm-bounds/checks/01/result.json) | yes | 0 | 0.387150 |
| warm-literals | [01](worker-feedback/warm-literals/checks/01/result.json) | yes | 0 | 0.261019 |
| warm-sort-bounds | [01](worker-feedback/warm-sort-bounds/checks/01/result.json) | yes | 0 | 0.421260 |

The grade-zero substitution and grade-one application pilots were replaced by the self-contained all-grade worker. Only these two unregistered files created during this task were retired, after root verified their canonical source snapshots and all earlier evidence. The [historical five-module draft](worker-feedback/review/five-module-draft/status.json) remains historical and was never sealed or freshly accepted. Its 18 attempts remain in the table. The final six modules do not import the retired pilots.

The original focused helper remains byte-for-byte unchanged for earlier attempts. A separately versioned `check-library.py` supports the original NormalizationComplexity namespace and authenticates its complete source/object cache pairs. Unchanged Bounds, Literals and SortBounds were warmed through bounded source-only feedback; no unproven object cache was trusted. SortBounds additionally has a [separate prepare-only record](worker-feedback/review/library-prerequisite-preparation/result.json). [Helper/prerequisite review](worker-feedback/review/library-helper-prerequisites.json) records the exact version distinction and the initially truncated aggregate retrieval of the first two warm results truthfully.

The development interface used fresh attempt labels and explicitly supplied authenticated peers:

```sh
python3 _build/resource-stratification-20261107/feedback/check-library.py WORKER NEW_LABEL MODULE --seconds 60 \
  --cache _build/resource-stratification-20261107/positive-base/build/default \
  --cache _build/resource-stratification-20261107/positive-stratified/build/default \
  --cache _build/resource-stratification-20261107/positive-source/build/default \
  --cache _build/resource-stratification-20261107/warm-bounds/build/default \
  --cache _build/resource-stratification-20261107/warm-literals/build/default \
  --cache _build/resource-stratification-20261107/warm-sort-bounds/build/default
```

**The task helper pins the pre-registration configuration.** It must not be reused against the newly registered live Dune without a new protected task baseline; the command above records the successful development interface, not authorization to bypass that guard. Focused output is not fresh assumption evidence.

## Preservation and archive identity

All **2,334 prior proof files**, original core/ZFC bytes, pinned configuration and HEAD/index/staged state remain exact. Only the final six additive proof files and the reviewed Dune insertion are accepted; the live proof count is now 2,340. [Registration](acceptance/final.json) and [release evidence](acceptance/release-final.json) enforce this scope. No commit or push was made.

The [acceptance manifest](acceptance/manifest.json) authenticates **174 artifacts** and the [source map](acceptance/source-map.json) verifies **57 canonical references**. Existing source snapshots are referenced rather than recopied, including the three unchanged prerequisite sources. The prerequisite reference catalog supplies source bytes only; every imported source was freshly compiled and recursively checked.

| Artifact | SHA-256 |
| --- | --- |
| Acceptance manifest | `d573d70960941ac0b20d64e7cd14883246e08e4c7ebb5c27e97f05ec5c08e2f0` |
| Final result | `ffdd2af9fe6cab4ddc4433b544b20b3b042105d1c40dd336d8cda0926f8f5648` |
| Feedback manifest | `1529b480baf75412fc45d3376a27acfdd7dcc9dd4acd082df8bcba51f871688a` |
| Snapshot manifest | `efff9cfcb83422c219a71d738e193d04aed1b35a1738bb18a2ca8aa6bf78d9e5` |
| Runner manifest | `30c000cb6fb3345ed8e507c3aef1c8d671ab2a0671c94d6b8d52a9515b254d3e` |
| Public coverage | `a0b6f7bd3bc1101849fa2bb7655056bc16b72249df7e070a7cf5b98e1a1d540f` |

The proof audit is independent of any subsequent note/PDF build. The next obligation is to realize the concrete positive producer/checker and its original-source interface inside the unchanged PTS, with the necessary computational and rank bounds, then compose the internal preservation and Bottom exclusion argument. The external source-coverage gate is complete; internal consistency is not claimed.
