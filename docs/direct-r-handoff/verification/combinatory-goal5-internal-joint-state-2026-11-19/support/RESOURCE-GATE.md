# Step 2: quantitative induction gate, 19 November 2026

The bounded binder frame is now constructed and interpreted. This closes a
local prerequisite, not uniform hereditary totality. The first remaining gate
is a source-derived bound for the lower-rank calls in that induction.

## What the checked frame provides

`ArithmeticJointFrameInitial.initialize` constructs the zero-depth frame from
actual original well-formed contexts. `ArithmeticJointBinderFrame.construct`
returns the same four model witnesses as the supported binder construction,
with both actual prefixes, the next numerical state and context bounds.
`ArithmeticJointFrameInterpretation.environment` derives the literal joint
environment. Its depth, seed and typing-capacity guards follow from that
state. Observing models and their inclusions, and the support-field envelope,
remain explicit. None of these declarations is the joint induction.

The numerical recurrence in `ArithmeticJointWorkerIteration` is elementary
even in a large structural step count: the count occurs in an exponent, not
as tower height. This is a useful result and should be retained.

## Why the remaining gate is substantive

The application branch of `NormalizedHereditarySubstitution.hereditary_step`
recurses on the hidden formation premises A, B and C as well as the visible
function and argument. Those hidden premises are not all subterms of the
visible application. Subject-code descent alone is therefore insufficient.

When the replaced function becomes a lambda, the same proof calls its outer
induction hypothesis on the *new* body and a single-substitution environment.
`ArithmeticJointBetaInputs.beta` already derives the strict rank decrease and
actual body typing. It does not bound that body's future replacement outputs
by the original source budget. The source and destination typing origins must
be reset for this call. The binder-state recurrence does not prove that reset
fits a uniform source-derived reserve.

Taking a common data ceiling D and bounding a lower-rank call by a function
F(D) larger than D does not close an invariant asserting that every result is
at most D. Iterating such coarse lower-rank bounds at every structural node
also does not establish the required polynomial tower height in the binary
source length. This is a failure of that proposed bound argument, not a
counterexample to the desired consistency theorem. An actual rank-sensitive
bound or an independently justified common body carrier is needed.

Finite least-relation induction is available in
`ArithmeticFiniteRelationInduction.induction`. It does not supply a small
source-derived derivation height. A finite saturation bound may be used only
with its real numerical cost; it cannot silently become a polynomial tower
height in the original binary length.

## The existing native bounds do not remove the gate

`NormalFormWorkCarrier.bounded_work` assumes `replacement_bodies V` /
`application_bodies V` for an already successful computation. Its beta clause
explicitly assumes `nodes body <= V`. The arithmetic counted-worker coverage
likewise starts with facts in an existing bounded worker relation. These
theorems bound work once a carrier has been justified; they do not supply
totality or that carrier from input typing.

The native memory route is also downstream of hereditary totality:

* `NormalizedHereditarySubstitution.sorted_replacement` uses `hereditary`.
* `RawTypeSubstitution.raw_substitution` calls `sorted_replacement` in its
  binder and application cases (lines 100, 116, 120, 139, 142, 143).
* `NormalizedMemorySubstitution.bound_replacement` uses `raw_substitution`;
  `safe_replacement` additionally calls `sorted_replacement` in both binder
  cases (lines 72 and 89).
* `NormalizedMemoryDescent.pass_safe` uses this substitution safety, and
  `rounds_normal` iterates it.
* `NormalizedSourceReductBounds.initial_descendants` uses the resulting
  memory normalization through `lean_normal`; the later field and complete
  construction bounds inherit this dependency.

These are legitimate native proofs. They are not EA deductions available
before the missing internal totality theorem, and importing their conclusions
as premises would not fill the internal proof. A simultaneous bounded argument
could reorganize these dependencies, but that argument is not yet present.

## Next proof experiment and stopping criterion

The first proposed simplification has now been rejected by an executable
counterexample. Keeping only a rank for each variable/term, giving a lambda
rank `max(a+1,b)`, and allowing an application of a function of that rank to
an argument of rank a with result rank b is insufficient. The toy checker
accepts `(S I I) (S I I)` at rank zero (all labels at most four). Four beta
steps reduce `S I I` to `lambda x. x x`; lifting them through both application
contexts gives the usual self-reproducing beta redex in eight steps. Its next
beta step returns itself. Thus these rank equations alone cannot justify
termination. The lost information is the matching domain/codomain typing of
the function and argument, not merely their maximum rank.

`rank-label-counterexample.py` retains the toy derivation and reduction trace
in `rank-label-counterexample.json`, with an exact tool receipt. This is a
finite diagnostic. `check-rank-label-counterexample.py` independently checks
the saved derivation and every contextual beta step, using a separate
capture-avoiding substitution implementation; it also passes. Neither is a
kernel theorem or a counterexample to the original
PTS typing judgment. No proof source or typing rule was changed. The next
candidate must retain actual classifier compatibility, not just rank labels.

Before adding further model wrappers, formulate a bounded invariant for
partial computations that retains rank information and the provenance of all
hidden classifier fields and beta bodies. Prove its substitution/continuation
step without invoking unbounded hereditary totality. A promising candidate is
a rank-annotated retained-memory invariant; ordinary native memory safety
cannot be reused unchanged for this purpose.

The next gate is complete only when an actual EA deduction bounds every
reachable body/field by an explicit supplied tower whose height is polynomial
in the original binary source length. It must cover lower-rank origin resets
and hidden formation calls. Once that is available, assemble uniform joint
typing/worker totality, original binary-source coverage, bounded soundness and
Bottom exclusion, then the literal EA cut. H-transfer remains later work.

This is a blocker for completing Step 2 by direct assembly of the current
lemmas; it is not an impossibility result for Step 2 or a need for user
permission. The roughly 70% progress estimate is a subjective assessment of
the planned formalization, not a count of files or proof obligations. The
previous 8–24 active-hour forecast is not a reliable completion estimate while
this quantitative invariant is unresolved. A planning allowance of several
focused days is more defensible, with substantial uncertainty and no proven
upper bound.
