# Continue step 2: raw substitution and original-source bounds

Five modules now prove the missing normal-output coverage. Step 2 is still
OPEN: actual original-L bounds and actual EA deductions remain mandatory.

## Proved interfaces

* NormalizedLeanOperations: canonical P = memory_pass (lean P), normal,
  erases to the subject, preserves lean fields, Safe at zero for normal
  subjects, and weakens literally. Normal result safety and renaming algebra.
* NormalizedLeanEnvironments: CoveredImages r G D sigma mu uses each resource
  Keep (mu i) (memory_replace mu (embed (G!!i))). It covers EVERY actual image
  witness, even with a different output-type index. Lifted coverage constructs
  the fresh variable's type payload. Single beta coverage uses canonical Pu at
  fzero and bare MVar elsewhere. No context proof is copied into binder images.
* MemoryNormalResults: a normalizable memory has a normal pass result. Proof:
  a pass that does not grow nodes is normal; otherwise induction on the gap to
  an existing normal result. This is ONLY a qualitative comparison device,
  never a final tower-height estimate. normal_results removes the synchronized
  pass-count premise from normal-result coverage. application_results and
  beta_results allow DIFFERENT function, argument and parent pass counts.
  reduction_replaced transports a memory reduction through a fixed substitution.
* NormalizedLeanCoverage.coverage: rank induction plus typing induction proves
  canonical actual hereditary output Q covered by rounds(S r)(replace mu leanP).
  Normal input, Environment r, erased images, Safe images at zero and PROVED
  CoveredImages are premises. bounded_fields gives ALL typing_fields Q <=
  max(context_bound, tower(S r, 2*M*K+2)); single_fields instantiates beta images.
* NormalizedLeanReadback.readback_coverage: for arbitrary RAW input P, any actual
  normal output witness Q read back from its subject is covered by ANY supplied
  normal round result of lean P. bounded_fields bounds all fields of Q by
  max(context_bound, tower(S R,2*M+2)), R an allowance bound on input P.
  It uses structural typing induction and the previous hereditary coverage in
  the lambda branch. Child functions/arguments use their OWN pass counts;
  normalization of a parent application was NOT silently assumed to imply
  normalization of its child memories after the same number of passes.

All canonical comparison uses syntactic lean uniqueness, including differing
output types. No proof irrelevance, axioms, target hypotheses or original-rule
changes. Fresh closure includes typed_readback's existing strong admission;
no new original normalization premise was introduced.

## Concrete next lemma: compose readback with hereditary replacement

Use a NEW workspace/baseline (2,760 proof files), keeping these five immutable.
Suggested module: NormalizedLeanTransport.v.

First add pure memory laws for pointwise image reduction:
  (forall i, memory_reduces (mu i) (nu i)) ->
  memory_reduces (memory_replace mu m) (memory_replace nu m).
Prove reduction under renaming using step_parallel/parallel_rename/parallel_reduces,
then lifting images and structural memory induction. Existing reduction_replaced
already handles reduction of the substituted source memory. No fresh axiom or
finite image table is needed.

Prove the following COMPOSED COVERAGE, to avoid growing intermediate proof sizes.
P : typ G t T is raw, readN t dt = Some N, PN : typ G N TN;
mu raw images, nu normal images; pointwise mu reduces to nu;
Environment r G D tau, erase(nu i)=tau i, Safe(nu i) D 0, CoveredImages r G D tau nu;
memory_normal(rounds h (memory_replace mu (lean P)))=true;
replace_nf r N tau=Some v, Q : typ D v V.
Conclusion canonical Q covered by that ORIGINAL raw-substituted memory result.

Proof route:
1. readback_coverage gives canonical PN covered by NP=rounds(S allowanceP)(leanP).
2. memory_replace nu preserves covers. Hereditary coverage gives canonical Q
   covered by NN=rounds(S r)(replace nu leanPN), which is normal.
3. replace nu leanPN reduces to replace nu canonicalPN and to NN; reaches_normal
   therefore gives replace nu canonicalPN -> NN.
4. Original replace mu leanP reduces to replace nu leanP (pointwise images),
   then to replace nu NP (reduction_replaced). reaches_normal connects this
   intermediate memory to the supplied original normal result.
5. normal_results compares (2)-(4); compose the two covers.
This handles a product's normalized domain even though its normal proof is not
stored explicitly: use its annotation's raw proof as P and readback-preserved
domain proof as PN. Do not bound PN's expanded proof size first.

## Raw-subject field theorem (still UNPROVED)

Induct on original auxiliary typing P, following RawTypeSubstitution.raw_substitution.
Use a common finite field budget B that bounds the target context, actual raw
image witnesses, and the normal result of the original raw-substituted leanP.
The root raw subject is bounded by input memory nodes and non-erasing growth.
Stored normal premises are bounded using the composed coverage lemma, not raw
recursive tower estimates. The product's domain uses the annotation-readback
case above. New binder context fields follow from the derived normal domain
bound. Raw image witnesses under binders use existing field-renaming bounds;
fresh variable fields are bounded by target-context fields. Existing
NormalizedNeutralSubstitution.lifted_images_bounded illustrates this, but do not
assume neutral images in the general theorem.

For child memory normal forms, use safe_replacement plus raw_images from
NormalizedEnvironmentAllowance, allowance_memory/pruned_safe for the input,
and the supplied raw image safety. Normal child pass counts may differ. Their
nodes are bounded by the parent's supplied normal result: reduce the relevant
parent submemory while retaining other fields, then apply
normal_form_bounds_reduct. No iteration at expanded derivation depth is allowed.

After raw substitution: assemble original source/packet field provenance,
including ALL scope/context/term codes. Use the existing shared Horn universe
and memory_bound for actual auxiliary construction only after the original-L
field-code bound is proved. Complete enumeration/guards/work and bounded coded
confluence/lifting for ALL actual producer queries. Then construct genuine
ElementaryArithmetic.derives [] bounded soundness and literal C^(2S).
Native bounds, normalization, standard truth and finite checks are not EA proofs.
