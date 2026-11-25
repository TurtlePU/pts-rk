# Cached parallel transport and local grade counterparts

**Step 2 remains active and unfinished.** These five modules bound actual
original checked certificates for parallel transport and the three local
grade obligations. Their finite-path recurrence has not been shown to fit
the supplied tower in original binary source length. No EA bounded-soundness
or `C^(2S)` deduction is added.

## One parallel instruction

`CertificateCachedParallel.instruction_cached` handles Stay, Product, Lambda,
Application and Beta in the original annotated parallel calculus. For input
support R, height at most D, and

```
certificate_mass(P) + context_mass(G) + nodes(source(s)) <= M,
```

it constructs the same actual output packet with main cache, support at most
`4*weight(s)*(R+1)`, height at most `4*weight(s)*(D+2)`, and mass at most
`mass_envelope(weight(s),coefficient(R,M))`. The input subject's nodes pay for
context extensions under binders. Recursive premises keep R, M and D fixed.
No recursively expanded output is used as the height of another equality
tower inside this single instruction.

`CertificateParallelResource` defines

```
B(M) = (2^M+M+64)^4
E(R,M) = span_mass_bound(R+1,B(M))
C(R,M) = (B(M)+E(R,M)+64)^4
F(0,C) = C
F(k+1,C) = (F(k,C)+1)^4.
```

The returned mass bound is F(weight(s),C(R,M)). All generated equality trees
use bounded original witnesses. `CertificateParallelPackets` bounds literal
binder replacement, conversion and dependent substitution. Lambda annotations
are retained. Beta changes neither the original typing rules nor its annotation.

## Finite paths and classifier comparison

`CertificateCachedParallelPaths.Limits` records support R, depth D and mass M.
Its conservative one-step advancement is

```
R' = 8*M*(R+1)
D' = 8*M*(D+2)
M' = F(2*M,C(R,3*M))+M.
```

`path_cached` iterates this explicit record. `span_common_packets` constructs
both actual typing packets at one common reduct; `type_comparison` uses their
retained budgets to obtain a type span. For classifiers, sort rigidity gives
equality of the written grades. The coarse advancement uses the packet mass
to bound the subject nodes; the instruction theorem retains the finer actual
instruction weight.

`CertificateCachedGradeTransport` supplies the three interfaces:

* selected-variable classification, including every enclosing binder via an
  original weakening construction preserving cache, support, depth and mass;
* application classification, constructing the substituted codomain classifier
  and comparing it with the cached result classifier;
* lambda inputs, comparing the domain classifiers and constructing the actual
  converted argument packet.

The variable/application result classifier stays within the original limits.
Substitution uses support 2R, depth 2D and mass `20*(M+1)^3`. The lambda cast
uses support 2R, depth D+1 and mass
`M+4*(M^2+M+1)+span_mass_bound(R,M^2+M+1)+1`.
These output bounds do not bound the entire comparison proof by the original
source's supplied tower. The intermediate common-reduct packets still use
the finite-path recurrence above.

## Remaining composition problem and next experiment

Repeated advancement can put an already enlarged support into the height
of a later equality-witness tower. Neither finite-path closure nor the small
returned classifier establishes the original-source bound for the intervening
comparison. Failure of this estimate is not a lower bound on all transports.
The exact arithmetic predicate records checker execution; its trace witness
does not automatically supply these additional transport witnesses.

The next experiment is canonical full readback from the existing positive
normalization certificates. Their weak-head expansion target is already proved
deterministic in `PositiveNormalizationEvaluation.witness_target_head_step`.
This suggests proving agreement of two accepted readbacks of the same term
without constructing a general join, then testing whether the existing partial
application/substitution workers respect that readback. A simultaneous source
construction for terms, types and typed equalities could use such coherence.
It would have to establish success from all sixteen source rules; normalization
of types must not become an assumed premise. This is an experiment, not an
adopted completeness theorem or an EA deduction.

Graph-model literature was also reviewed: Plotkin's
[set-theoretical model construction](https://homepages.inf.ed.ac.uk/gdp/publications/Set_Mod_lambda.pdf)
and Siek's [finite-graph semantics](https://arxiv.org/abs/1707.03762) concern
untyped operational semantics and related models. They do not provide the
annotated dependent-type grade-coherence theorem or arithmetic bounds needed
here. No such model or new semantic conversion rule was added.

The original PTS, checker, producer, A/C/J, note/PDF and all earlier proof
sources are unchanged. [Fresh verification](CHECKS.md).
