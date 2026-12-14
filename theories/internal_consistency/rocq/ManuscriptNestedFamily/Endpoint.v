(** Original application equality with both typed endpoints and a measured
    formation of their common classifier at the original parent allowance. *)
From ManuscriptMeasuredEqualityCaller Require Assembly.
From ManuscriptMeasuredRules Require Generic Classifier.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptNestedFamily Require Children Publication.

Theorem application_classifier : Assembly.application_classifier.
Proof. exact(Children.classifier Publication.install). Qed.

Theorem at_rule : Generic.at_rule Classifier.joint RuleGraph.application_eq.
Proof. exact(Assembly.application application_classifier). Qed.

Print Assumptions application_classifier.
Print Assumptions at_rule.
