# Quantitative contract for the unchanged positive producer

This construction describes the accepted quantitative theorem chain. The
[fresh proof audit](acceptance/final.json) includes full recursive kernel checking
and exact pristine assumption comparison. It supersedes the proposed
higher-order profile in the earlier [design review](review/all-stage-quantitative-review.md).
The original annotated syntax, six typing rules, external source-checking
contract and producer remain unchanged.

## Independent bound on accepted certificates

An external scoped syntax adds `Keep(main,garbage)`. Renaming and substitution
traverse both parts, including under binders. A memory beta step retains the
annotation and argument and adds a fixed zero-sort marker. Its erasure is the
original annotated beta step. Administrative movement of a retained payload
through application preserves memory size; every beta step increases it by at
least two nodes.

The memory pass erases exactly to the existing greedy pass and has an
exponential size bound. This agreement alone would not bound other reduction
strategies. The additional parallel-reduction proof establishes confluence,
and every original reduction chain lifts with exactly the same beta count.
Consequently a memory normal form bounds the length of every original chain
and the node count of every original reduct.

`MemorySafe` combines original all-occurrence rank safety of the erasure with
typed, rank-safe retained payloads in their actual binder contexts. A pass
lowers positive degree; a final zero-degree pass removes administrative
redexes. Original typing therefore constructs a normal form after `d+1`
passes, with scaled size at most `tower(d+1)(2*nodes(t)+2)`. This proof uses
original rank descent and preservation, not an existing final normalization
or resource theorem.

The independent original-reduction profile `Profile t H M` bounds every
reduction length by H and every reduct's node count by M. The actual positive
N/A/W checker induction gives, in particular,

```
checkN t d = true -> Profile t H M ->
normal_size d <= 8^(3*((H+1)*(M+1)+M)+2).
```

Each structural child decreases syntax size or phase; an expansion successor
decreases the original reduction height. The estimate applies to every
accepted certificate and does not assume an output cap. Canonical uniqueness
is proved independently but is not required by this argument. The raw greedy
counterexample only refutes a typing-free shortcut.

## Actual workers and source production

The raw quantitative interfaces retain failure, eager children, target
computation and rejecting callback frames. The stage-one substitution and
stage-two application bounds combine independent data, call, peak-syntax and
primitive-charge estimates. Successful all-stage estimates use the actual
returned certificate cap, then account separately for literal stored stage
labels. Original typing derives successful formation-grade transfer to the
unchanged producer's conservative allowance.

For source cap s and returned certificate cap C, the actual producer's
recorded resource and serialized history both fit

```
source_output_cap s C <= 2^(2^(2^(2*(2*s+C+2)^2+10))).
```

The memory/profile theorem supplies C from original typing. Existing complete
support compression supplies `s=64*(N+1)^3`, where N is the original
finite-alphabet serialized source-certificate size. A separate proof bounds
the compressed original annotated subject's unary encoding by this same cap;
binary SortRule labels cannot simply be charged as unary values.

The accepted theorem
`PositiveNormalizationTypedSourceResources.compressed_typed_source_tower`
requires only the original closed source check and concludes both

```
run_resource encodeN (produce_run empty compressed_source)
  <= tower (256*(N+1)^3+18) 2
code_size (encode_history (execution (produce_run empty compressed_source)))
  <= tower (256*(N+1)^3+18) 2.
```

These are recorded syntax resources and encoded-data sizes. They are not
machine-time, bit-time or serialization-time bounds.

## Native auxiliaries and composition

The quantitative development bounds the actual existing quotation, numeral,
index, annotated lifting and substitution programs and their constructed
witnesses. Binary stored fields give explicit unary input bounds; literal
substitution bounds the transformed subjects omitted from ordinary main-call
frames. The existing joint checking/lifting realization is bounded for all
N/A/W traces, including false answers. The stage-zero native substitution
history retains its concrete constructors and independent replacement check.

Uniform checking endpoints also apply to successful all-stage outputs:
output checking is derived from the operation and checked inputs. In the W
case, agreement derives the actual target and bounds it. This does not assume
that the target was separately accepted.

The concrete syntax assembler applies a chosen method head at each original
history node to its quoted fields, assembled children and auxiliary terms.
Its size charges all three. Finite concrete auxiliary-request aggregation
derives the auxiliary cap from the actual witness builders. The request
interface contains data caps and independent external checking traces, never
supplied auxiliary terms or their sizes. Witnesses are constructed along the
finite tree without a choice principle. The final aggregation and source
integration pass the same fresh proof audit.

For fixed method-head bound D, per-frame request-count bound K and a fixed
finite list of literal auxiliary constants, put
`c=assembly_constant fixed D K`. The source integration constructs assembled
syntax with size, source recorded resource and serialized history all bounded
by `tower(256*(N+1)^3+c+30)2`. Its request policy must satisfy the independently
stated input/trace interface; arbitrary history nodes do not automatically
supply those traces. Fixed implementation parameters are essential: this is
not a uniform cubic-height claim for arbitrarily growing D or K.

The eventual common all-stage method assignment, typing and native source
admission remain separate obligations; a syntax-size theorem does not
establish them.

## Supplied tower and remaining interpretation boundary

The numerical interface assumes `N<=L`, `2^(L-1)<=z` and
`tower(z/2)2<=B`. For `L>=8280`, the source tower height
`256*(N+1)^3+18` is at most `z/2`; smaller lengths have an explicit fixed-height
bound. For the full assembled syntax, use offset `c+30` and its separately
proved threshold `16+4*(8*256+c+30)`; the source-only cutoff 8280 is not reused
for the native constants. Identifying this interface with the exact arithmetic proof-number
codec and proving the intended domain's closure remain interpretation work.
The finite bound is explicit, not an assertion that the small cases already
belong to a proposed domain.

No result here proves internal arithmetic soundness, a native domain, native
source admission, or the closed consistency inhabitant. Goal 4 remains
complete and goal 5 remains open. The next proof stage must define D and K(C)
independently of execution success, establish their resource and closure laws,
and complete native soundness before comparing the specified arithmetic
sentence and its Hilbert/MM0 realization.
