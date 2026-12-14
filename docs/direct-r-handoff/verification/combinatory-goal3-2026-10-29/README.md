# Goal 3: cumulative bounded normal fragments

The user requested continuation of goal 3, reusing completed work. This
version adds 39 safe Agda modules (3,933 physical lines) to the accepted
743-module goals1/2 baseline. All baseline proof sources are byte-preserved;
only `Everything.agda` gains imports. No Rocq/MM0 proof or checker changed.

## Status

Goal3 is accepted under the fixed-grade contract below. The unchanged fresh782
driver passed in1892.291s, exit0/zero warnings. All782 project modules occur in
the checked import closure; copied/live sources and driver/compiler hashes
match. Launch28Oct23:54:52UTC, process completion29Oct00:26:25.291,
retrieved/audited00:26:38.834. See `final/result.json` and `final/audit.json`.
Independent mathematical and note/PDF reviews also passed.

## Checked interfaces

| Obligation | Source/declaration |
| --- | --- |
| Actual generated bounded model | `PTSFragments`: Con, Ty, TmAt, Tm, Sub; irrelevant bounds preserve data computation |
| Scope, annotations, labels, ranks | `PTSFragmentsBounds`, `FragmentCodeBounds`, `FragmentRankBounds.bounded-ranks`; derived catalogue ceiling g+2 |
| Uniform separate-budget embedding | `PTSFragmentCofinality.diagonal N d = N + max d ((32+4d+N)*N)` and actual all-sort constructors |
| Coherent inclusions and coverage | `PTSFragmentsLaws`; `PTSFragmentsAdequacy.Original` quotes every original typed input |
| Input-only application grade | `FragmentOperationBounds.graded-application`; `PTSFragmentsApplication.Application.apply`, `apply-include`, `classifier` |
| Other model operations | `PTSFragmentsOperations`: Pi, compiled lam, instantiate, actions, composition, universe coding and comprehension; exact data agreement and inherited laws |
| Exact finite carriers | `PTSFragmentContexts`, `PTSFragmentFibre`, `PTSFragmentValues`, `PTSFragmentSubstitutions`, `PTSFragmentTypedEnumeration`; both ordinal roundtrips, including Fin0 |
| Actual native finite programs | `NativeFiniteChoiceTables`, `NativeFiniteEnumeratedTables`; original typing, selector forward beta, equality reflection |
| Actual graded application | `PTSFragmentsChurchApplication.At`; exact whole-value code and classifier, cumulative square in `PTSFragmentsChurchApplicationLaws` |
| Native inhabitant extraction | `PTSFragmentsChurchActual.At/Types`, fixed-argument application extraction; term/type inclusion coherence on arbitrary native choices |
| Native sizes and ranks | `NativeFiniteChoiceSize`: exact retained-annotation counts; original carrier/operator formation ranks in Programs/Tables |
| Whole-value computation | `PTSFragmentsExamples`: closed history and inclusion comparisons are refl |

## Scope

Grades bound the direct combinatory data. Derived catalogue/formation rank
bounds are not generic expanded-native redex-rank bounds. Weakened declaration
payload has the explicit `(32+5g)*g` bound. Complete finite raw-input maxima
are effective, deliberately coarse operation envelopes; no elementary runtime
or practical compilation claim is made. The main carriers remain independently
generated deductions; their established checker equivalence supplies exact
finite filtering, not a replacement typing judgment.

Native application returns a heterogeneous whole-value code. Actual native
unquotation is typed in a chosen fibre; fixing an argument gives application
and extraction into its result type. Typing accepts arbitrary Church inputs;
selector computation/reflection and the cumulative application square concern
represented inputs. Term/type extraction-inclusion laws also hold for arbitrary
native choices. No native no-junk, heterogeneous dependent eliminator, internally
quantified all-grade evaluator or goal5 consistency theorem is asserted.

## Evidence map

- `final/`: unchanged full driver, frozen manifest, accepted result/audit and
  exact source snapshot. Run through `fresh.py`; launch and completion are
  recorded separately from retrieval.
- `root-feedback/`: successful/failed incremental checks, exact commands,
  dependency manifests and content-addressed root source versions.
- `worker-bounds/`, `worker-fibres/`, `worker-church/`: worker probes, accepted
  immutable sources, commands/hashes and independent contract reviews.
- Named installation directories retain each frozen source manifest and
  verified live dependency hashes. `install-bundle.py` requires an accepted
  predecessor manifest to replace any existing source.
- `note/`: two successful builds, final35-page source/PDF, all-page render
  hashes,276 validated proof badges/303 links, and visual review of pages1,20–22.
  All250 previous proof badges and the introduction/future sections are retained.

The aggregate incremental check hit its development3GiB heap limit in an
existing source module (111.240s, exit251); this is not a proof error or fresh
acceptance. The final driver retains its original options. Early rejected
feedback, including unsupported indexed matching warnings, is retained; final
worker milestones have zero warnings. One initial snapshot race exited before
compiler launch and has no proof-check result. No staging, commit or push.
