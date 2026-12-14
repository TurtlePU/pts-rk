(** Compose the whole-source writers, the original Bottom instance and the
    guarded pass. The record lists exactly the signed branches supplied here. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalCompletion Require Leaves.
From ManuscriptSignedApplication Require Endpoint.
From ManuscriptAnnotatedEquality Require Fold Client.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk IndexLeaf.
From ManuscriptFinalSort Require Sort.
From ManuscriptFinalBinder Require Pi Lam.
From ManuscriptFinalApplication Require PortBound Endpoint.
From ManuscriptFinalConv Require Endpoint.
From ManuscriptStrongRoot Require Strong.
From ManuscriptOuterPass Require Endpoint.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptArithmeticDecoration Require SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic.
Record remaining:Type:=Cases {
 transitivity_case:Fold.branch RuleGraph.transitivity_rule;
 beta_case:Fold.branch RuleGraph.beta;
 product_case:Fold.branch RuleGraph.product_eq;
 lambda_case:Fold.branch RuleGraph.lambda_eq
}.
Definition handlers (r:remaining):Fold.handlers.
Proof.
 intros k rank. destruct k;try solve[exfalso;cbn [RuleGraph.rank]in rank;lia].
 - exact Leaves.reflexivity_case.
 - exact Leaves.symmetry_case.
 - exact(transitivity_case r).
 - exact(beta_case r).
 - exact(product_case r).
 - exact(lambda_case r).
 - exact ManuscriptSignedApplication.Endpoint.rule.
 - exact Leaves.classifier_case.
Qed.
Definition leaf k (write:Walk.writer k):Main.writer k.
Proof. intros G e c v a b w req site guards recursive.
 exact(PortBound.erase_calls k write G e c v a b w req site). Qed.
Theorem writers (r:remaining):forall k,Main.writer k.
Proof.
 intros k;destruct k.
 - exact(leaf _ Sort.write).
 - exact(leaf _ IndexLeaf.write).
 - exact Pi.write.
 - exact Lam.write.
 - exact ManuscriptFinalApplication.Endpoint.write.
 - exact(ManuscriptFinalConv.Endpoint.with_replay(Client.service(handlers r))).
Qed.
Theorem elaborate (r:remaining):TraceEndpoint.elaborates.
Proof. exact(Strong.elaborate(writers r)). Qed.
Theorem from_cases (r:remaining):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact(ManuscriptOuterPass.Endpoint.from_elaboration(elaborate r)). Qed.
Print Assumptions writers.
Print Assumptions elaborate.
Print Assumptions from_cases.
