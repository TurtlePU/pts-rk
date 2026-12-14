# Continue step 2: original-source bounds, then actual EA deductions

The complete local code budget is now proved. Six new modules supply:

* MemoryScopeCoverage: maximum binder scope of memory, monotone under sharing
  coverage; quiet administrative passes preserve it; scopes(m)<=n+nodes(m).
* NormalizedScopeFields: actual maximum scope across ALL auxiliary typing and
  context premises; syntactic uniqueness even across different output types;
  normal-subject completeness from the ambient context plus lean memory scopes.
* NormalizedReadbackScopes: actual readback/hereditary/composed normal output
  scopes bounded by ORIGINAL input memory, matching the accepted field bounds.
* NormalizedHornFieldBounds: complete context/term code envelopes; supported
  subject and actual normal single-substitution profiles; trimmed readback
  derivations in a uniform finite local code universe.
* NormalizedBoundedHornCoverage.complete: every existing auxiliary judgment
  has a finite Horn derivation from its actual grade support R, complete term
  fields F, and ALL premise scopes K. This covers all seven judgment constructors
  and their readback premises, including the constructed substituted codomain.
* NormalizedHornCompleteResources: actual memory and accepted shared tables from
  those three bounds. F,K,R<=tower(h,seed), seed>=128 gives code budget
  <=tower(h+S R+108,seed+36) and actual memory
  <=tower(h+R+200,seed+64). No expanded-proof-depth tower height is used.

Do not assume these are original-L bounds: K and F must still be derived.
Candidate enumeration/validation work, all-query provenance and actual EA
bounded soundness/literal C^(2S) deductions remain. Step 2 stays OPEN.

## Next concrete helper: classifier scopes without expanded output size

Use a new baseline/workspace after this acceptance. Suggested module
NormalizedScopeStructure.v. Do not change these accepted sources.

1. Prove scopes <= root scope + constructor count by judgment_induction:
   context_scopes W<=n+wf_size W; typing_scopes P<=n+typ_size P.
   Likewise wf_size W<=memory_nodes(context_memory W) and
   typ_size P<=memory_nodes(typing_memory P), using the literal definitions.
2. Adapt NormalizedFieldStructure.renaming_exists (fuel induction) to scopes.
   Premises m+typ_size P<=K and context_scopes WD<=K; conclusion exists actual
   Q:typ D(rename rho t)(rename rho T), typing_scopes Q<=K.
   For product, the normalized-domain source proof is body_domain PB, STRICTLY
   smaller than PB. Its renamed proof gives the child context. Each body premise
   consumes one source constructor, paying for target scope m+1. There is no
   multiplication or iteration of tower heights along this proof.
3. Lookup should rename an ORIGINAL declaration proof directly into the full
   context, not repeatedly bound sizes of weakened outputs. Prove lookup_origin:
   from W:wf G and i, obtain a prefix Delta, declaration A, PA:typ Delta A(Ua),
   lookup-renaming rho:Delta->G, G!!i=rename rho A,
   typ_size PA<=wf_size W. Induct on context length; a fresh variable uses fsucc,
   an older variable composes its original rho with fsucc. Use context_size PA
   for the original prefix proof. Scope-renaming then gives every actual lookup
   classifier scope<=n+wf_size W; uniqueness transfers to arbitrary witnesses.
4. Classifier scopes are then <=n+typ_size P. All non-variable cases reuse
   original actual premises; the variable case uses (3). Combine with the node
   comparison in (1), and the existing classifier_fields bound.

## Original-source assembly

Normal metadata in a raw source judgment can be bounded from raw child memories
using accepted readback/composed coverage; classifier scopes use the helper
above. The fixed Horn overhead reconstructs bounded actual child memories.
Charge recursion along ORIGINAL written source structure, including context
normalization, not expanded proof size. Rank compression already gives grades
<=2L (NormalizedBinaryInitialization), where L is original binary length.

Preserve provenance for generated queries. A generic syntax-depth bound applied
to an expanded reduct is NOT sufficient: it could add tower height proportional
to a tower-sized subject. Do not silently replace original L by expanded syntax
or trace length. Continue native original-source composition and full work bounds,
then genuine ElementaryArithmetic.derives [] bounded soundness and literal C^(2S).
