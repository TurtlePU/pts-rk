# Continue step 2: normal hereditary coverage

Four lean-memory modules are at fresh acceptance. No output simulation or
original-L field bound is yet proved. Actual EA deductions remain the endpoint.

Proved: `lean P` deletes repeated context-proof payloads at sort/variable leaves.
It prunes the existing complete memory and erases to the same annotated subject.
For normal t, every field of P is <= max(context_fields W, fields(lean P)).
It is quiet (all payloads normal, administrative propagation permitted), unique
even when output type indices differ, and renames/weakens literally for normal
subjects. Normal shared-memory results preserve `covers`: compare both sides
after the same sufficient pass count and use memory confluence. This does NOT
simulate independently reduced duplicate payloads at intermediate states.

`lean_zero` proves Safe (lean P) G 0 for every normal subject P, without a
proof-size or sort-label bound in the conclusion. The local typing_budget only
supplies an existential finite support before quiet_zero removes that bound.
For normal images represented by memories mu_i safe at zero and Environment r,
memory_replace mu (lean P) is Safe at r, normal after r+1 passes, and all its
descendants have nodes <= tower(r+1,2*M*K+2) when lean P <= M and each image <= K.
Bare fresh variables therefore keep the image memory budget under binder entry.

## Intended remaining lemma (UNPROVED)

Let canonical P := memory_pass (lean P). For normal P it is memory-normal and
has the same field maximum. Prove hereditary replacement output Q is covered
by the normal result of memory_replace mu (lean P), then use complete_fields
to bound every actual Q, including its context fields. Quantitative comparison
must use the original substituted memory, not the growing output proof size.

The environment invariant must retain each substituted variable TYPE payload:
resource i := Keep (mu i) (memory_replace mu (embed (G !! i))).
Require canonical image witness Qi covered by its normal resource result.
An invariant requiring Qi covered by mu_i ALONE is false for the fresh binder
variable: mu_fzero is a bare MVar but Qi also stores shift A'.

Fresh binder: resource normalizes to Keep (MVar fzero) (shift N_A), where N_A is
the normal memory of replaced embedded A. Its erasure is A' by the successful
replacement readback. Embedded A' prunes N_A. Old variables use literal lean
weakening, memory renaming/pass commutation, and covers. Initial full canonical
image memories cover their own resource by dropping the extra type payload.
Single beta images use canonical Pu at fzero and bare variables elsewhere;
the shifted type payload cancels the single substitution literally.

Add the elementary memory algebra needed by this proof: normal/quiet renaming,
memory_apply/pass/rounds commute with renaming (reuse memory_rename_subst),
rounds for Keep/Pi/Lam, and embedded-erasure coverage. Reuse the existing
TypingMemoryCarrier.memory_readback/rounds_keep rather than silently assuming
the normal memory erasure equals the hereditary result. Its proof uses weak
readback transport, not an original normalization theorem.

Prove coverage by rank induction and structural auxiliary judgment induction,
matching NormalizedHereditarySubstitution.hereditary_step. It can quantify over
ALL actual successful output witnesses, using lean_unique to compare with the
constructed local witness. Existing hereditary supplies qualitative output and
head-grade information; its new-lambda case uses Lower(r-1) on the actual normal
lambda body. Normalize the function and argument memories first, compare their
normal covers using cover_app, and normalize that application. Normal-form
coverage then relates the lower-rank beta body's memory to the original parent
normal form. The original complete application retains every PA/PB/PC/PUN field.

Avoid a needless general arbitrary-memory preservation proof: pass_safe plus
safe_mono proves Safe for any number of passes; quiet_zero lowers normal child
results to allowance zero. A newly formed application is bounded at r by the
old function classifier, exactly the existing hereditary rank argument.

After the normal hereditary simulation: derive raw substitution field bounds
using it on stored normal premises; handle source readback/preservation and all
source constructors without iterating towers at expanded proof size. Recover
all local scope/context/term codes from actual memory provenance. Then compose
Horn enumeration/guard/construction costs, all producer queries and the actual
EA bounded-soundness and literal fully relativized C^(2S) deductions.

## Proof-engineering notes

Rocq rewriting of lean equalities needed `cbn [rename] in HA',HB',...` before
rewriting constructor outputs, because the implicit sort type indices otherwise
remained `rename rho (U a)`. No proof irrelevance or unsafe cast was used.
clear_contexts is a raw memory function; clear_exact handles the application's
outer classifier Keep using actual classifier constructor shape. quiet helpers
are syntactic and do not assume every quiet memory is typed.
