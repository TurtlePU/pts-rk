(** Price the two forward erasures and their selected signed keys. The
    physical substitution itself bounds the contractum in the scheduled raw service. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic RoundBudget.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptArithmeticPass Require Workspace TowerFunding.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptCompactGuards Require Guards.
From ManuscriptPricedSubject Require Prefix.
From ManuscriptPricedLift Require Profile.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPricedReturn Require Heights Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition side (e a:RoundLogic.env):=Payment.erased(Endpoint.height e a).
Definition budget (e a:RoundLogic.env):=Q(Composition.weight(e 20)(HitTyping.app_cert a)).

Lemma charge G e a:le G(Prefix.output(side e a)(Endpoint.height e a))(budget e a).
Proof.
 pose(z:=Endpoint.height e a).
 apply Double.mono.
 change(le G(Storage.steps 53(Profile.base(Payment.erased z)z))(Composition.weight(e 20)(HitTyping.app_cert a))).
 eapply transitive;[|apply (Heights.parent G 82);lia].
 apply (Payment.steps G 53 81 z);[lia|lia|apply Heights.unit|].
 apply Heights.add;[apply reflexive|].
 eapply transitive;[apply(Heights.times G 16 4 0 z);[cbn;lia|apply Heights.start]|apply Heights.grow;lia].
Qed.

Section Funds.
Context (G:list formula)(e:RoundLogic.env)(fund:derives G(RoundBudget.funding e)).
Lemma raw_room:le G(Guards.width(it 768(e 20)))(e 2).
Proof. eapply right_equality;[apply symmetry;part fund|]. unfold Guards.width,Room.raw.
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma six_room:le G(Guards.width(it 768(e 20)))(e 6).
Proof. eapply right_equality;[apply symmetry;part fund|]. unfold Guards.width,Room.six.
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma physical_room:le G(e 18)(it 768(e 20)).
Proof.
 eapply left_equality;[apply symmetry;part fund|].
 eapply transitive;[apply ManuscriptPassRounds.RoundBudget.service;part fund|].
 apply ArithmeticTermTowerBounds.height_monotone.
 unfold ManuscriptPassRounds.RoundBudget.service_levels,TowerFunding.stride.
 pose proof ManuscriptPassRounds.RoundBudget.receiver_fits;lia.
Qed.
Lemma source_room:le G(e 12)(it 768(e 20)).
Proof. eapply transitive;[|apply ArithmeticTermTowerBounds.increasing];part fund. Qed.
Lemma input_height a:le G(e 12)(Payment.inputs(Endpoint.height e a)).
Proof. eapply transitive;[|eapply transitive;[apply Heights.start|apply Heights.grow;lia]].
 eapply transitive;[|apply Endpoint.entering];part fund. Qed.
End Funds.
Print Assumptions charge.
Print Assumptions physical_room.
