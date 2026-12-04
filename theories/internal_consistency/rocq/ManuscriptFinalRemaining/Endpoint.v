(** Install the three unary equality cases on the actual source query. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Select Anchored.
From ManuscriptSignedAnchor Require Walk ClientAt Entry.
From ManuscriptFinalMidpoint Require AnchorRule.
From ManuscriptAnchoredApplication Require Endpoint.
From ManuscriptFinalBeta Require Anchored.
From ManuscriptFinalCompletion Require Endpoint.
From ManuscriptFinalWalk Require Main.
From ManuscriptFinalSort Require Sort.
From ManuscriptWholePair Require IndexLeaf.
From ManuscriptFinalBinder Require Pi Lam.
From ManuscriptFinalApplication Require Endpoint.
From ManuscriptStrongRoot Require Strong.
From ManuscriptOuterPass Require Endpoint.
From ManuscriptArithmeticDecoration Require SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace.
From ManuscriptAnnotatedRefl Require Endpoint.
From ManuscriptSignedLogical Require Logical.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Theorem reflexivity_case:ManuscriptSignedAnchor.Walk.branch RuleGraph.reflexivity_rule.
Proof.
 intros G e c a cs w past pos root ls guard tests. apply Query.put;intros J f m v fit req.
 change (derives J(Query.inputs(act f e)(rename_term f c)
   (rename_term f(ej(a 0)(a 1)(a 4)(a 4)(a 5)))v))in req.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 destruct(Select.from_query _ _ _ _ _ _ _ _ _ req)as [num cap mark rw sw L R].
 pose(w0:=Fold.move _ _ _ _ m w). pose(trace:=Fold.trace _ _ w0).
 exact(ManuscriptAnnotatedRefl.Endpoint.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace num L R
   (Fold.receiver _ _ w0)(Fold.six _ _ w0)
   (Clock.positive _ _ _ 1280 _ ltac:(vm_compute;lia)(Agreement.entry _ _ _ trace)cap mark)rw sw).
Qed.
Local Abbreviation branch:=ManuscriptSignedAnchor.Walk.branch.
Definition handlers (product:branch RuleGraph.product_eq)(abstraction:branch RuleGraph.lambda_eq):
 ManuscriptSignedAnchor.Walk.handlers.
Proof.
 intros k rank;destruct k;try solve[exfalso;cbn [RuleGraph.rank]in rank;lia].
 - exact reflexivity_case.
 - exact ManuscriptAnnotatedHandlers.Anchored.rule9.
 - exact AnchorRule.rule10.
 - exact ManuscriptFinalBeta.Anchored.beta.
 - exact product.
 - exact abstraction.
 - exact ManuscriptAnchoredApplication.Endpoint.rule.
 - exact ManuscriptAnnotatedHandlers.Anchored.rule15.
Qed.
Theorem elaborate_from_binders (product:branch RuleGraph.product_eq)(abstraction:branch RuleGraph.lambda_eq):
 ManuscriptFormationJoin.TraceEndpoint.elaborates.
Proof.
 apply Strong.elaborate.
 intros k;destruct k.
 - exact(ManuscriptFinalCompletion.Endpoint.leaf _ Sort.write).
 - exact(ManuscriptFinalCompletion.Endpoint.leaf _ IndexLeaf.write).
 - exact Pi.write.
 - exact Lam.write.
 - exact ManuscriptFinalApplication.Endpoint.write.
 - exact(Entry.with_position(ClientAt.service(handlers product abstraction))).
Qed.
Theorem consistency_from_binders (product:branch RuleGraph.product_eq)(abstraction:branch RuleGraph.lambda_eq):
 derives nil ArithmeticCutCheckerTrace.consistency.
Proof. exact(ManuscriptOuterPass.Endpoint.from_elaboration(elaborate_from_binders product abstraction)). Qed.
Print Assumptions elaborate_from_binders.
Print Assumptions consistency_from_binders.
