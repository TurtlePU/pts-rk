(** Original application and beta at operand grade at most one. The actual
    lambda origin fixes that grade to one. Both source projections close. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFusedOuterSourceCases ArithmeticFusedOuterSourceSimulation ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterSourceRows
 ArithmeticFusedOuterPassSingle ArithmeticFusedOuterApplication ArithmeticFusedContractedPriceDestination ArithmeticFusedContractedPriceOrigins
 ArithmeticSelectedCodomainLeaves ArithmeticFusedOuterSourceRules ArithmeticSourceBinderOffsets ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceParallelContractum
 ArithmeticSourceLocations ArithmeticMaximumFunctionality.
Module ArithmeticFusedOuterSourceOne.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero).
Local Ltac field d:=first [exact d|exact (and_left _ _ _ d)|let r:=constr:(and_right _ _ _ d) in field r].
Local Lemma funding:384+10000<=16384.
Proof. apply Nat.leb_le;vm_compute;reflexivity. Qed.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z lo hi
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (p 12)))(low:derives G (Le (p 12) one)):
 derives G (ArithmeticSourceTypedEndpoint.typed (at_model b)(p 2)(p 3)u z (p 13)).
Proof.
 pose (src:=ArithmeticFusedOuterSourceRows.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs low).
 pose (room:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (pass:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ (ArithmeticSourceBetaLeafCases.frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)).
 eapply (ArithmeticFusedOuterSourceCases.beta ArithmeticFusedOuterApplication.physical);[exact obs|exact mx|exact low|].
 eapply (ArithmeticFusedOuterSourceSimulation.ready ArithmeticFusedOuterPassSingle.simulation true _ _ _ _ _ _ _ _ (p 11)(p 12) Zero _ _ (p 13)).
 - field src.
 - exact low.
 - unfold ArithmeticFusedOuterSourceSelect.work,ArithmeticSelectedCodomainLeaves.sorted;repeat first [field src|apply and_intro].
 - exact pass.
 - eapply ArithmeticFusedContractedPriceDestination.covered;[exact (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ room)|
   exact (ArithmeticFusedContractedPriceOrigins.beta 10000 funding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)].
Defined.
Definition application G b e mid stop r d h C p w s mode v q j k u z lo hi
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (w 15)))(low:derives G (Le (w 15) one)):
 derives G (ArithmeticSourceApplicationSelection.target mode (at_model stop) p w u z).
Proof.
 pose (arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (room:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (pass:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ (ArithmeticSourceApplicationObservations.frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)).
 eapply (ArithmeticFusedOuterSourceCases.application ArithmeticFusedOuterApplication.physical);[exact obs|exact mx|exact low|].
 eapply (ArithmeticFusedOuterSourceSimulation.ready ArithmeticFusedOuterPassSingle.simulation _ _ _ _ _ _ _ _ _ (w 14)(w 15) Zero _ _ (w 16)).
 - exact arg.
 - exact low.
 - exact (ArithmeticFusedOuterSourceRules.application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 - exact pass.
 - eapply ArithmeticFusedContractedPriceDestination.covered;[exact (and_left _ _ _ (and_right _ _ _ room))|
   exact (ArithmeticFusedContractedPriceOrigins.application 10000 funding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)].
Defined.
End ArithmeticFusedOuterSourceOne.
Print Assumptions ArithmeticFusedOuterSourceOne.beta.
Print Assumptions ArithmeticFusedOuterSourceOne.application.
