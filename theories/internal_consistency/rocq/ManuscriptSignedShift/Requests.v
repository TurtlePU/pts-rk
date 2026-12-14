(** Supply only requests that occur in the original clause. The beta
    contractum obtains its scope from the actual substitution; transitivity
    calls both physical subcertificates at their common midpoint. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticPairDeductions.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptProbeDepth Require DepthCalls.
From ManuscriptSignedShift Require Export Branch.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition kind_of (b:bool):=if b then Signed else Step.
Definition child_rows G a r x:=TypingViews.premises G(a 1)(Succ(a 0))(EquationProgram.child r x).
Definition smaller G a e:=forall b n d s t k,derives G(Le(Succ d)e)->derives G(Le k n)->
 derives G(raw(a 0)(a 1)(op(kind_of b))[n;d;s;t])->derives G(ticket a(Job(kind_of b)n d s t k)).
Ltac cutoff K:=first[exact K|apply ArithmeticSuccessorDeductions.successor_monotone;exact K].
Ltac original O:=first[exact(O 0 _ _ eq_refl)|exact(O 1 _ _ eq_refl)|exact(O 2 _ _ eq_refl)].
Lemma supply G a r x k (F:derives G(setup a))(K:derives G(Le k(x 0)))(O:ext G a r x)(C:child_rows G a r x)
 (rec:smaller G a(component r x 1)):forall i j,nth_error(inputs r x k)i=Some j->derives G(ticket a j).
Proof.
 cases r;intros [|[|[|[|i]]]] j eq;cbn[inputs nth_error] in eq;try discriminate;try(destruct i;discriminate);
 inversion eq;subst;clear eq.
 all:lazymatch goal with
 | |-derives _ (ticket _ (scoped ?n ?k0 ?t))=>
    apply(term_ticket _ a n k0 t F);[cutoff K|first[apply(old_scope _ _ n t F);original O|
       exact(contractum _ _ _ _ _ _ F(O 1 _ _ eq_refl)(O 2 _ _ eq_refl)(O 3 _ _ eq_refl))]]
 | |-derives _ (ticket _ (Job Step ?n ?d ?s ?t ?k0))=>apply(rec false n d s t k0)
 | |-derives _ (ticket _ (Job Signed ?n ?d ?s ?t ?k0))=>apply(rec true n d s t k0)
 end.
 all:first[solve[apply DepthCalls.bin_left]|solve[apply DepthCalls.bin_right]|solve[apply ArithmeticPairDeductions.right_bound]|
 solve[cutoff K]|solve[exact(C 0 _ _ eq_refl)]|solve[exact(C 1 _ _ eq_refl)]].
Qed.
Theorem clause G a r x k (F:derives G(setup a))(K:derives G(Le k(x 0)))(B:regs_fit G(a 0)r x)(H:heads_fit G(a 0)r x)
 (O:ext G a r x)(C:child_rows G a r x)(rec:smaller G a(component r x 1)):derives G(ticket a(source r x k)).
Proof. apply(build _ _ _ _ _ F K B H O (supply _ _ _ _ _ F K O C rec)). Qed.
Print Assumptions clause.
