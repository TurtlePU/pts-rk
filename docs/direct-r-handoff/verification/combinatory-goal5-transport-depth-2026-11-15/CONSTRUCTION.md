# Source initialization and one bounded dependent beta transport

Stage 2 remains open. This checkpoint supplies the local classifier estimate,
full-source initialization and the proposed one-beta test; it does not prove
the whole producer's transport bound or any new EA deduction. The source,
checker, producer, A, C and specified J are unchanged.

## Exact classifier bounds

The new height is zero at Sort/Variable and one plus the maximum premise
height at each binary typing constructor, including Conversion. It ignores
term fields and equality trees, whose sizes are charged separately.

[CertificateClassifierBounds](../../../../theories/self_consistency/CertificateClassifierBounds.v)
proves that renaming preserves height, substitution adds at most the maximum
replacement height, and product extraction does not increase it. For the
literal existing raw classifier `execute`:

- Input support R, environment support Q and R <= Q give output support
  `Q+R*h(p)`.
- Input and environment heights at most E give output height at most
  `E+h(p)^2`.

Both apply to the old dependent reconstruction through its exact erasure
theorem. [CertificateClassifierMass](../../../../theories/self_consistency/CertificateClassifierMass.v)
gives mass at most `(2*M+4)^(3^h(p))`, when input mass plus context mass is at
most M and each environment classifier has mass at most M. This bounds one
call; iterated calls still require an independent composition argument.

## Initialization on every accepted full source

[ExplicitCompilerSpans](../../../../theories/self_consistency/ExplicitCompilerSpans.v)
and [ExplicitCompilerDepth](../../../../theories/self_consistency/ExplicitCompilerDepth.v)
use the original mutual source induction, covering all sixteen clauses.
For source size s <= N, compiled context, term/endpoints and classifier
packets have support at most `2*N*s` and depth at most `3*s`.
The argument charges every conversion and binder transport to its written
source premise; it does not count the expanded compiler output as source size.

[ExplicitCompilerInitialization.binary_initialization](../../../../theories/self_consistency/ExplicitCompilerInitialization.v)
applies these bounds after actual accepted-source reconstruction and rank
compression, using the original binary input length L: support `2*L^2` and
depth `3*L`. A subsequent reconstruction has support at most
`2*L^2*(3*L+1)` and depth at most `3*L+9*L^2`.

## The same beta output has all of the claimed properties

[CertificateSpanPackets](../../../../theories/self_consistency/CertificateSpanPackets.v)
retains the original checked premises when peeling conversion spines. A
peel spending k of support R leaves premise support R-k, strictly smaller
premise heights, and joint premise mass at most the original mass.

[CertificateBetaTransport](../../../../theories/self_consistency/CertificateBetaTransport.v)
and [CertificateBetaMass](../../../../theories/self_consistency/CertificateBetaMass.v)
start with P checking `app (lam Ann body) u : T` and a supplied classifier
PC checking `T : U_r`. If their supports are R and Q and the masses of P,
PC and the context are at most M, the constructed P' checks `body[u] : T`
in the original six-rule system, with:

- support at most `max(3*R,Q)`;
- height at most `2*h(P)+h(PC)+3`;
- mass at most `(M+1)*E(R,M^3)+20*(M+1)^3`, where
  `E(R,N)=2+2*(R+1)*(bound(tower(R,N))+1)` and
  `bound(N)=(2^N+4)^(4*N)`;
- literal next classifier execution `(r,raw PC)`, for every environment.

These properties hold for the same output packet. Annotation conversion and
the final type conversion use actual equality trees chosen by the bounded
span-erasure theorem. The body/argument substitution is the existing checked
substitution. No native subject-reduction or typing-uniqueness theorem is
assumed to manufacture the packet. No bidirectional relation replaces the
target typing judgment.

## Remaining gate

The producer also transports through function positions, substitutions and
the three grade lemmas. Root classifier retention does not yet prove closure
of a corresponding invariant at their recursive calls. Expanded certificates
may be much larger than the original source. Inserting a tower-sized current
radius as the height of a new tower would not establish the supplied-tower
comparison. A failed estimate is not a lower bound on necessary execution.

Complete that reachable-state composition with actual code/operation bounds,
then construct `ElementaryArithmetic.derives []` bounded-soundness and the
literal `C^(2S)` deduction, relativizing every checker-trace variable. Standard
natural-number theorems and this local checkpoint do not constitute those
deductions. H transfer, the specified J implementation and Hilbert/MM0 export
remain the later stages in the existing roadmap.
