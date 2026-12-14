(** Install the three unary equality cases on the actual source query. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Select Convert Turn.
From ManuscriptAnnotatedRefl Require Endpoint.
From ManuscriptSignedLogical Require Logical.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Theorem reflexivity_case:Fold.branch RuleGraph.reflexivity_rule.
Proof.
 intros G e c a cs w past root ls guard tests. apply Query.put;intros J f m v fit req.
 change (derives J(Query.inputs(act f e)(rename_term f c)
   (rename_term f(ej(a 0)(a 1)(a 4)(a 4)(a 5)))v))in req.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 destruct(Select.from_query _ _ _ _ _ _ _ _ _ req)as [num cap mark rw sw L R].
 pose(w0:=Fold.move _ _ _ _ m w). pose(trace:=Fold.trace _ _ w0).
 exact(Endpoint.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace num L R
   (Fold.receiver _ _ w0)(Fold.six _ _ w0)
   (Clock.positive _ _ _ 1280 _ ltac:(vm_compute;lia)(Agreement.entry _ _ _ trace)cap mark)rw sw).
Qed.
Theorem symmetry_case:Fold.branch RuleGraph.symmetry.
Proof. exact(ManuscriptAnnotatedHandlers.Turn.rule9). Qed.
Theorem classifier_case:Fold.branch RuleGraph.conversion_eq.
Proof. exact Convert.rule15. Qed.
Print Assumptions reflexivity_case.
Print Assumptions symmetry_case.
Print Assumptions classifier_case.
