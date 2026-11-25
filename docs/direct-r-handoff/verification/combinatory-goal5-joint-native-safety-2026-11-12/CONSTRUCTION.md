# Joint native preservation and the admission boundary

The positive application/substitution histories now have a single native
signature with five families: normal substitution, atomic substitution,
selected substitution, weak-head substitution, and application. Its fifteen
rules retain the prior eleven substitution cases and add selected application
plus the atomic, lambda and expansion application returns. Input and output
term/certificate codes are literal indices. Checking answers need not be true.
A history is evidence of a successful computation shape; it is not an admission
proof for an arbitrary accepted original source certificate.

The application invariant is the exact-U4 package AP(a,b,e). It shares a
single Boolean algebra for the three canonicality guards and contains the
conditional map Holds(a) -> Holds(b) -> Holds(e). Its methods construct all
three guards and the map. For selected application, GP(c,a), GP(c,b), AP(a,b,e)
compose to GP(c,e); neither the output guard nor its truth is assumed.
The lambda and expansion returns derive their guards from the actual child
checking traces.

Opening the checking algebra before the joint history fold keeps all five
endpoint motives at U4. Source endpoints recover the source substitution
check at true, or the supplied function check for application. Target endpoints
recover checking at the actual substituted term or literal application and
returned certificate. The native history fibres remain U18 and the full
consumer types U19. These ranks are not the U4 motive ranks.

A separate opened-algebra consumer derives Gen of a certificate from any
normal, atomic or weak-head positive checking trace, including the existing
rejecting sort/variable shape. It makes no claim that arbitrary term labels
are generated. Generation has rank U6, but the opened generation algebra gives
a U4 checking motive. The previously accepted continuation can therefore keep
certificate generation once the corresponding checking trace is available.
This does not supply a total parser or construct the trace from arbitrary Gen.

The current worker also exhibits the earlier normal-input obstruction:
both delta inputs normalize positively, but delta delta is rejected at every
worker stage and has no positive certificate. The original source checker
rejects that subject. Source typing and classifier information must be
internalized to establish successful-history availability; conditional safety
alone cannot prove it. See ADMISSION-ANALYSIS.md for the exact original lemmas
and the corrected dependency order.

The source-sensitive invariant, native admission, full transition/lookup/
comparison integration, native resource bounds with the fixed exceptions,
literal K(C), the exact arithmetic proof codec and the final J(NAT(C))
inhabitant are not established by these consumers. Checkpoint 1 and goal 5
remain open; goal 4 remains complete.
