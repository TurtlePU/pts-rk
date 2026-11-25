# Bounded standard witnesses and execution

Step 2 remains open. This batch closes intermediate standardization-code
bounds; it does not construct the whole auxiliary typing bound or EA proofs.

`StandardReductionPrograms` serializes actual standard-reduction programs.
Execution is equivalent to a standard derivation with the recorded count.
`StandardWitnessBounds` bounds original reduction size and annotated encoding
growth. `StandardTransportWitnesses` constructs executable standard witnesses
from counted original beta and parallel paths.

`StandardPullbackTrace` constructs the whole finite list used to pull back
normal-order steps, with a Boolean checker and code/counter bounds for every
row. `StandardHeadCosts` and `StandardProgramCosts` instrument the actual head
and structural program execution, including original substitution and binder
lifting. Their work model counts constructors and word operations, not machine
bits or Rocq execution time.

`ElementaryTowerEnvelopes` bounds fixed arithmetic expressions by fixed added
tower height. `StandardWitnessEnvelopes` gives execution overhead 39 and
pullback-code overhead 27. `SourceStandardWitnesses` obtains actual source
program codes/counters bounded by `tower(L+30,L+15)`, where L is the original
binary equality-proof length. `ReadbackComparisonWitnesses.transport_trace`
constructs a checked complete pullback list with bound
`tower(h+k+57,seed+19)` from a k-round parallel span and readback expansion
fuel at most `tower(h,seed)`.

The readback-fuel bound is still an explicit input. Full `check_trace` work
(normal-step transitions, term equality and decoding) is not yet instrumented.
Standard-program work alone is not that whole checker. Auxiliary field/grade
support, complete construction bounds and actual
`ElementaryArithmetic.derives []` bounded-soundness/C^(2S) data remain open.
The original source, checker, producer, PTS and A/C/J are unchanged.

[Fresh evidence](CHECKS.md). The next proposed argument and its unproved
obligations are retained in [NEXT.md](support/NEXT.md).
