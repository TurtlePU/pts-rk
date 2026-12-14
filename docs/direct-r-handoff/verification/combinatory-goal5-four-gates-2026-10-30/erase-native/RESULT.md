# Native erasure occurrence frame

`ResourceOccurrenceEraseNative.v` is held at SHA256
`d1cc12270433d2b91b80f7267cfc4914e00b9b6e735d90f0911b552ca026c42a`.
Final bounded incremental erasecheck03 exited 0 in 36 seconds, with 11 closed
assumption reports. The 32 compiled project dependencies match the live bytes.
Joint fresh/kernel/pristine acceptance remains separate.

The native frame has four explicit C1 indices: annotation, erased argument,
input certificate, and output certificate. Its constructor retains raw Gen4
for annotation, erased argument and the opaque certificate `k`. The endpoints
are exactly `application (abstraction k) nil` and `k`. No resource-validity
proof for the erased argument, endpoint-typing result or checker answer is a
field. The frame fibre has rank 8; its constructor type has rank 8. Endpoint
and payload generation have full type rank 7; consuming an arbitrary frame to
produce generation or extract data has full type rank 9. The original Gen4
predicate and carrier are unchanged.

Projection beta is proved for arbitrary constructor payloads, including the
source annotation and erased argument. Generation follows from an arbitrary
inhabitant of this indexed frame. Equality between data projections and the
indices of an arbitrary Church inhabitant is not claimed. The external raw
parser has exact success/failure and total-outcome theorems. Every successful
raw parse has a genuinely originally typed native frame witness; the parser is
not presented as an internal C1 destructor. Exact original source beta and
resource checker agreement are established separately in ResourceTypingBeta.

The first frame check passed in 111 seconds, including the inherited Native
frame dependency. Coverage check02 failed after 124 seconds at a missing
symmetry import. The target-only pinned `-time` profile retained its subsequent
final conversion error and identified 12–19 seconds per repeated whole-tail
substitution, plus an 18-second projection unification search. The final proof
retains the same constructor at a checked displayed frame-family type,
normalizes only each next argument domain, and explicitly instantiates the
projection theorem. These changes preserve native programs and endpoints.
The profiling setup's first copy attempt hit Dune's read-only copied input;
no compiler ran in that attempt. All failures and commands are retained.

This file proves generated frame shape, generation, payload preservation and
coverage. It does not prove a resource-validity transport rule, uniform
resource soundness, native raw parsing, or consistency.
