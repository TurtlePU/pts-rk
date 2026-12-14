# Continue step 2, not a stopping checkpoint

The current memory experiment does NOT yet establish whole-construction
bounds in original binary L. Actual EA bounded soundness and literal C^(2S)
remain absent. Preserve all 2,634 current proof files and the unchanged index.

NormalizedTypingMemory decorates actual auxiliary wf/typ data using existing
memory/Keep. Erasure is the original annotated subject; a type_payload erases
to its actual type. context_fields/typing_fields include every written
subject/type, normal domain and recursive context/typing premise. fields_retained
bounds these maxima by the actual decoration nodes. memory_supported proves
MemorySafe at the existing grade R, hence normality after R+1 passes and bounds
on ALL memory descendants. The initial decoration size is not yet bounded in L.

TypingMemorySubstitution derives original typed/safe simultaneous substitution
from actual auxiliary environments, including every decorated image's garbage.
All descendants of the substituted memory have nodes <= H(R,M), where
H=tower(R+1,2*M*M+2), when input memories/images have at most M nodes.

NormalizedTypingPruning constructs actual pruned auxiliary judgments, preserving
fields, support and memory. Every resulting weak script has code bound
script_cap(R,M)=(8*M*M)^(3^H(R,M)), from typing_fields(P)<=M and support R.
This does not change original strong acceptance or bound ignored payloads
without pruning. The theorem also covers the application's dependent B[U]
readback, deriving its profile from the actual single environment.

NEXT CRITICAL GATE: prove coverage/tracking of output auxiliary fields by the
memory construction through hereditary/raw substitution and normalization.
Memory descendants alone do not bound arbitrary auxiliary output proofs.
Administrative Keep propagation can move function metadata out of an
application; a literal-subtree invariant for whole typing memories may be too
rigid. Need an explicit typed coverage relation permitting the required
administrative rearrangements/sharing, with quantified field/arity bounds.
Do not assume this simulation. Weak scripts are already handled by pruning.
The target-context memory MUST also be counted in a complete carrier: with
empty source context/images, a substituted sort may still use an arbitrarily
large target wf proof WD. raw_descendants/normal_descendants intentionally
bound only the substituted memory, not this separate WD. A global simulation
must retain context_memory WD as an additional shared component (or construct
its bounded reachable counterpart), rather than silently assuming it small.

Possible initialization: build a decorated ORIGINAL sixteen-rule source proof
before normalizing its type fields. All written terms/contexts/premises have
ExplicitSourceSize <= original quote code_size <= binary L. Native
AutomaticBound.safe_syntax_bound gives rank S(d+N) under context literal/node
bounds, so a source-sized memory can have polynomial/linear rank and mass.
This avoids assuming a bound on the already-expanded normalized auxiliary
proof. But a source decoration without an output simulation is only another
local lemma, not the exit gate. Read ExplicitJudgments.v, ExplicitSourceSize.v,
NormalizedHereditarySubstitution.v and PositiveNormalizationMemoryReduction.v.

Finite DAG pruning may later avoid bounding expanded proof-tree size: prove
actual bounded labels/checking and source coverage first. Do not substitute
conditional finite search for the missing field tracking. Stage-2 endpoint
is still actual ElementaryArithmetic.derives [] bounded-soundness and C^(2S).
