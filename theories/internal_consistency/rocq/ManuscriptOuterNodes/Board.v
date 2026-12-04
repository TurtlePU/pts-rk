(** Payments and unchanged guards on the scheduled outer pass edge. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPositiveRouting Require HitTyping Settings RoundBudget.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPassCertificateCost Require Composition Double.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Section Site.
Context (G:list formula)(e:env).
Context (m:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e)).
Lemma old_v:le G(e 12)(e 20).
Proof. part fund. Qed.
Lemma raw_v:le G(e 10)(e 20).
Proof. part fund. Qed.
Lemma old_raw:le G(e 12)(e 2).
Proof. eapply right_equality;[apply symmetry;part fund|].
 eapply transitive;[apply old_v|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma v_room j (h:j<=1280):le G(it j(e 20))(e 2).
Proof. eapply right_equality;[apply symmetry;part fund|apply ArithmeticTermTowerBounds.height_monotone;exact h]. Qed.
Lemma six_room:le G(Workspace.price(e 2))(e 6).
Proof. unfold Workspace.price;eapply transitive with(t:=it 256(Room.raw(e 20)));[apply ArithmeticTermTowerBounds.monotone;eapply left_equality;[apply symmetry;part fund|apply reflexive]|].
 eapply right_equality;[apply symmetry;part fund|];unfold Room.raw,Room.six;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply reflexive. Qed.
Lemma six_marks:le G(e 6)(e 8).
Proof. eapply left_equality;[apply symmetry;part fund|];eapply right_equality;[apply symmetry;part fund|].
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma marks_room:le G(Workspace.price(e 2))(e 8).
Proof. exact(transitive _ _ _ _ six_room six_marks). Qed.
Lemma copied op xs(row:derives G(fact(e 13)(Succ(e 12))op xs)):derives G(fact(e 7)(Succ(e 6))op xs).
Proof. eapply AgreementRebase.store;[exact(Settings.old_raw _ _ m)|exact(Settings.raw _ _ m)| |exact(Settings.old_typing _ _ m)|
 exact(Settings.dest_typing _ _ m)| |exact row ];let w:=constr:(and_right _ _ _(and_right _ _ _ m))in part w. Qed.
Lemma cost old c (key:le G old(e 12))(price:derives G(Composition.ticket(e 20)old c)):le G c(e 2).
Proof. eapply transitive;[exact price|];eapply transitive;[apply(Composition.width _ _ _ (e 20)(reflexive _ _));exact(transitive _ _ _ _ key old_v)|].
 apply v_room;lia. Qed.
End Site.
