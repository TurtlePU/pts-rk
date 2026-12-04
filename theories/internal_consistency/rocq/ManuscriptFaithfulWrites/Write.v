(** Install the transformed lookup at the caller's index, retaining the
    independently selected classifier and grade. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticLookupConstructors ArithmeticCallArguments ArithmeticCallBounds.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFaithfulWrites Require Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).

Lemma at_index G W P V K D E i j A g h (ij:derives G(Eq i j))(gh:derives G(Eq g h))
 (found:derives G(Faithful.output W P V K D E i A g)):derives G(Faithful.output W P V K D E j A h).
Proof.
 apply and_intro;eapply ArithmeticCallArguments.three_equal;
 [apply eq_reflexivity|exact ij|apply eq_reflexivity|exact(and_left _ _ _ found)|
 apply eq_reflexivity|exact ij|exact gh|exact(and_right _ _ _ found)].
Qed.

Lemma grades G b W V D E A g (pay:derives G(Payment.room b W V D E A g)):
 derives G(GradeSplice.space V b E g).
Proof.
 destruct(Payment.grade_fields _ _ _ _ _ _ _ _ pay)as [prefix head].
 exact(and_intro _ _ _ prefix(and_intro _ _ _ head(and_right _ _ _(and_right _ _ _(and_right _ _ _ pay))))).
Qed.

Theorem newest G b W P V K D E A g i Y h
 (raw:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (pay:derives G(Payment.room b W V D E A g))(code:derives G(row W P Code[D]))
 (idx:derives G(Eq i Zero))(shift:derives G(row W P Shift[Zero;A;Y]))
 (rank:derives G(Eq g h))(image:le G Y b):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i Y h).
Proof.
 apply(at_index _ _ _ _ _ _ _ Zero i _ g h(ArithmeticEquality.symmetry _ _ _ idx)rank).
 apply and_intro.
 - exact(ArithmeticLookupConstructors.zero _ _ _ _ _ _ raw code shift
    (Payment.lookup _ _ _ _ _ _ _ _ _ _ pay(zero G b)image)).
 - exact(GradeSplice.install G true b V P(Succ W)K E g Zero Zero six
    (grades _ _ _ _ _ _ _ _ pay)(zero _ _)(zero _ _)(eq_reflexivity _ _)).
Qed.

Theorem older G b W P V K D E A g i j X Y l h
 (raw:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (pay:derives G(Payment.room b W V D E A g))(code:derives G(row W P Code[A]))
 (idx:derives G(Eq i(Succ j)))(tail:derives G(row W P Lookup[D;j;X]))
 (grade:derives G(HeadFacts.lookup V K E j l))(shift:derives G(row W P Shift[Zero;X;Y]))
 (rank:derives G(Eq l h))(index_bound:le G i b)(image:le G Y b)(grade_bound:le G h b):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i Y h).
Proof.
 pose(succ_bound:=left_equality _ _ _ _ idx index_bound).
 apply(at_index _ _ _ _ _ _ _ (Succ j)i _ l h(ArithmeticEquality.symmetry _ _ _ idx)rank).
 apply and_intro.
 - exact(ArithmeticLookupConstructors.successor _ _ _ _ _ _ _ _ raw code tail shift
    (Payment.lookup _ _ _ _ _ _ _ _ _ _ pay succ_bound image)).
 - exact(GradeSplice.install G false b V P(Succ W)K E g j l six(grades _ _ _ _ _ _ _ _ pay)
    (ArithmeticCallBounds.forget_successor _ _ _ succ_bound)
    (left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ rank)grade_bound)grade).
Qed.
Print Assumptions newest.
Print Assumptions older.
