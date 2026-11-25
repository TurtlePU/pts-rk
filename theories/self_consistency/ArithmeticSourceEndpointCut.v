(** The two actual source endpoint obligations suffice for the exact guarded
    consistency sentence. Both the rule induction and the cut deduction
    are shared with the hereditary-worker formulation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticCutCheckerTrace ArithmeticTypedSourceGradedTree ArithmeticTypedSourceGradedCut
 ArithmeticSourceBetaSelection ArithmeticSourceBetaEndpointRule ArithmeticSourceBetaHeadCases ArithmeticSourceApplicationSelection ArithmeticSourceApplicationEndpointRules ArithmeticSourceApplicationHeadCases.
Module ArithmeticSourceEndpointCut.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic.
Theorem derive (application:ArithmeticSourceApplicationSelection.endpoints) (beta:ArithmeticSourceBetaSelection.endpoints_with true):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof.
 exact (ArithmeticTypedSourceGradedCut.FromCases.derive
   (ArithmeticTypedSourceGradedTree.cases_with (ArithmeticSourceApplicationEndpointRules.direct application) (ArithmeticSourceBetaEndpointRule.joined beta))).
Qed.
Theorem from_nodes (application:ArithmeticSourceApplicationHeadCases.nodes) (beta:ArithmeticSourceBetaHeadCases.nodes):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (derive (ArithmeticSourceApplicationHeadCases.endpoints application) (ArithmeticSourceBetaHeadCases.endpoints beta)). Qed.
End ArithmeticSourceEndpointCut.
Print Assumptions ArithmeticSourceEndpointCut.derive.
Print Assumptions ArithmeticSourceEndpointCut.from_nodes.
