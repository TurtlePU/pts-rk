(** The worker, syntax and normality horizons of the original target
    suffice for the nested rank-two call at either source selection. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticSourceLocations ArithmeticSourceBinderTrip ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticSourceApplicationSelection ArithmeticSourceApplicationObservations ArithmeticGuardedSourceReserve ArithmeticProjectedSourceReserve ArithmeticTypedSourceGradeCertificate
 ArithmeticTypedSourceBoundedSupport ArithmeticFusedHigherReturnCost.
Module ArithmeticFusedHigherRankTwoSourceRoom.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Local Lemma admissible:384+10000<=16384. Proof. apply Nat.leb_le;vm_compute;reflexivity. Qed.
Definition at_location G N v (m:derives G (conditions (at_model N)))(cash:derives G (Le (tower 10000 v)(seed N))):derives G (room (at_model N) v).
Proof. apply and_intro;[exact m|apply and_intro;[eapply transitive;[exact cash|apply ArithmeticTypedModelSyntax.syntax_cover]|apply and_intro;
 [exact cash|eapply transitive;[exact cash|apply ArithmeticTypedModelSyntax.normal_cover]]]]. Defined.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G (room (at_model b) v).
Proof. eapply at_location;[eapply ArithmeticSourceBetaCommonRoom.target_model;eapply ArithmeticSourceBetaCommonRoom.available;exact obs|
 exact (ArithmeticGuardedSourceReserve.beta_seed 10000 admissible _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)]. Defined.
Definition application G b e mid stop r d h C p w s mode v q j l u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j l u z):derives G (room (at_model stop) v).
Proof.
 pose (m:=and_left _ _ _ (and_right _ _ _ (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs))).
 eapply at_location;[exact m|]. destruct obs as [base child digit frame su co]. destruct base as [ce seg fund en rest rule sb gr old].
 pose (m0:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (high:=ArithmeticGuardedSourceReserve.application G (78+10000) ltac:(apply Nat.leb_le;vm_compute;reflexivity) b e mid stop r d h C p (Succ (w 15)) rule seg fund en rest
 ltac:(eapply and_left;eapply ArithmeticTypedSourceGradeCertificate.product;[exact m0|apply ArithmeticTypedSourceBoundedSupport.same_context;exact m0|exact child|exact gr])).
 exact (ArithmeticProjectedSourceReserve.price 10000 (78+10000) ltac:(apply Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ seg en high digit).
Defined.
End ArithmeticFusedHigherRankTwoSourceRoom.
Print Assumptions ArithmeticFusedHigherRankTwoSourceRoom.beta.
Print Assumptions ArithmeticFusedHigherRankTwoSourceRoom.application.
