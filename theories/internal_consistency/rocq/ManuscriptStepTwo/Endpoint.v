(** Original-source elaboration and the guarded EA consistency sentence. *)
From Stdlib Require Import List.
From ManuscriptSignedProduct Require Product.
From ManuscriptLambdaTransport Require Endpoint.
From ManuscriptTransportService Require Endpoint.
From ManuscriptFinalRemaining Require Endpoint.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptOuterPass Require Endpoint.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic.

Theorem elaborate : TraceEndpoint.elaborates.
Proof.
  exact (ManuscriptFinalRemaining.Endpoint.elaborate_from_binders
    (ManuscriptSignedProduct.Product.rule ManuscriptTransportService.Endpoint.service)
    (ManuscriptLambdaTransport.Endpoint.rule ManuscriptTransportService.Endpoint.service)).
Qed.

Theorem consistency : derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (ManuscriptOuterPass.Endpoint.from_elaboration elaborate). Qed.

Print Assumptions elaborate.
Print Assumptions consistency.
