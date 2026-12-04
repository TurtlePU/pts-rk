(** Original rules 6 and 11 on a physical cut or weakening request.
    The two rules share the root data, receiving models and schedule. *)
From ManuscriptFundedBetaEndpoint Require Endpoint.
From ManuscriptFundedApplication Require Endpoint.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedSource Require Fees Site Inspect Bill.
From ManuscriptObservationCost Require Import BoundedWalk.
Lemma application:ManuscriptFundedSource.Site.at_layout false.
Proof.
 intros G mode e v s a ps n g tape w m Z setup geometry ready data fees fit trace syntax num ctx old children use.
 exact(ManuscriptFundedApplication.Endpoint.at_layout G mode e v s a ps w tape n g Z
  setup geometry ready data(Bill.paid _ _ geometry fees)fit trace syntax(Frame.validate G e(w 2)(w 3)m num ctx)old children use).
Qed.
Lemma beta:ManuscriptFundedSource.Site.at_layout true.
Proof. exact ManuscriptFundedBetaEndpoint.Endpoint.at_layout. Qed.
Definition from_ready G (signed mode:bool):=
 (Inspect.run signed (if signed as k return ManuscriptFundedSource.Site.at_layout k then beta else application)) G mode.
Print Assumptions from_ready.
