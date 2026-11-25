# Source resources and the growth test

The actual six-rule `PositiveNormalizationSourceCoverage.produce` now has
an instrumented execution and an input-only resource bound. The instrumented
program returns the same option result on every raw certificate, including
failure. Product, abstraction and application record both child executions in
the declared eager order. Conversion executes only its subject premise; the
other premise and equality code remain stored input data. Successful application
children invoke the existing instrumented worker at the original computed
`formation_budget`, without replacing it by an extracted typing proof.

Source frames reuse the existing finite history codec and begin with a source
marker. They store the rule, scope, literal context, complete source certificate
and optional output. Worker histories are embedded unchanged. Formation charges
reuse the declared literal-scan and node-traversal model. The resource remains
call count plus primitive charges plus serialized field volume plus optional
output-certificate size. Serialized data volume is not serialization time.

`source_input` adds scope, a context weight and a source weight. Context weight
counts one per declaration plus its original `encodingSize`. Source weight
counts each visited source node, its complete serialized input certificate,
its operational term fields and the weights of the children actually traversed.
Thus repeated stored subtrees are charged. Numerical labels in operational
terms are still charged by value. Child input caps, including the incremented
binder scope and extended context, fit the parent cap. Every application stage
is at most twice that cap.

Write `P(x)=16*(x+1)^5`, and let `A_r` be the already accepted numerical
application envelope. Define `F_r(x)=P(P(x)+A_r(P(x)))`. If the source input is
at most `s` and its traversed depth is `d`, the declared resource is at most
`F_(2*s)^d(s)`. In particular the single numerical function
`source_envelope(s)=F_(2*s)^s(s)` bounds it. The encoded whole-source history
has size less than six times this envelope. These theorems require neither
typing, source checking nor successful production.

For a closed raw certificate with serialized size `N`, the existing rank
compression puts `source_input` at most `64*(N+1)^3`. This accounts for scope
increments, numerical labels and repeated stored certificate subtrees. It
therefore instantiates the whole-source resource and history bounds at a
polynomial cap in the original serialized input size. It does not charge the
compression computation itself. Acceptance preservation is reused from
`RankCompression`; no second proof of that theorem or altered checker is added.

The bound is deliberately separated from the intended arithmetic resource
contract. The [growth test](GROWTH.md) proves that this particular coarse
source envelope already dominates a tower whose height is at least doubly
exponential in its numerical input. This is a lower bound on the *majorant*,
not on the execution it bounds. It does not prove that the consistency goal
is unattainable, and it does not supply the exact comparison with proof-code
height `floor(p/2)`.

The first improvement is also checked: stage-one application's returned
certificate size is at most four times the product of the two input-certificate
sizes, with size zero for `None`. This uses the existing stage-zero substitution
product bound and assumes no typing or successful input checks. The coarse
history envelope for that same stage is much larger. Subsequent callbacks
consume returned data, not their children's accumulated histories; separating
these quantities is the next resource experiment.

All seven modules pass [fresh acceptance](acceptance/final.json): 83 public
reports closed (194 total), 65 sources/66 objects exact, full recursive VM
checking and fresh pristine assumption comparison. All 2366 prior proofs and
Git bytes are preserved; only the seven additions and exact Dune registration
change the proof development. [Commands](COMMANDS.md) retain every focused
failure/timeout and actual final-stage receipt. This is dependency-closure
acceptance, not full repository CI.

These traces still do not construct or bound every native transformed-subject
index and lifting, substitution or checking witness. Native admission, the
independent domain D and K(C), their closure/comparison laws, terminal separation
and the exact consistency/Hilbert/MM0 construction remain open. Goal 4 remains
complete; goal 5 remains open. See [the remaining work](NEXT.md).
