(** Price raw, six and physical fields from the actual entering digit. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptPassRounds Require RoundBudget RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticPass Require Workspace TowerFunding.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptCompactGuards Require Guards.
From ManuscriptPassCertificateCost Require Double Composition.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition window(e:RoundLogic.env):=it 960(e 20).
Section At.
Context G (e:RoundLogic.env) (fund:derives G(ManuscriptPositiveRouting.RoundBudget.funding e)).
Lemma old_width:le G(e 12)(e 20). Proof. part fund. Qed.
Lemma store:le G(e 16)(window e).
Proof.
 eapply left_equality;[apply symmetry;part fund|].
 eapply transitive;[apply(RoundBudget.history G(e 21)(e 20));part fund|].
 apply ArithmeticTermTowerBounds.height_monotone;unfold RoundBudget.history_levels,RoundBudget.service_levels,TowerFunding.stride.
 pose proof RoundBudget.receiver_fits;lia.
Qed.
Lemma raw_room:le G(Guards.width(window e))(e 2).
Proof. eapply right_equality;[apply symmetry;part fund|].
 unfold Guards.width,window,Room.raw;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma six_room:le G(Guards.width(window e))(e 6).
Proof. eapply right_equality;[apply symmetry;part fund|].
 unfold Guards.width,window,Room.six;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma ticket n D E old s T g (typed:derives G(GradeInduction.typed(e 12)(e 13)n D E old s T g)):
 le G(Double.ceiling(Composition.weight(e 20)old))(it 32(e 20)).
Proof. apply Composition.width;[apply reflexive|].
 exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 typed)old_width). Qed.
Lemma ticket_room n D E old s T g (typed:derives G(GradeInduction.typed(e 12)(e 13)n D E old s T g)):
 le G(Double.ceiling(Composition.weight(e 20)old))(e 6).
Proof. eapply transitive;[exact(ticket _ _ _ _ _ _ _ typed)|].
 eapply transitive;[|exact six_room];unfold Guards.width,window;
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
End At.
Print Assumptions store.
Print Assumptions ticket_room.
