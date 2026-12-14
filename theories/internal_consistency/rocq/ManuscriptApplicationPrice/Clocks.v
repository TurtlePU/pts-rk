(** The hidden product costs seventeen pairing-height levels. This is a
    single reserve on the raw operand height throughout the traversal. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical Renewal.
From ManuscriptRetainedBudget Require Budget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation steps:=Storage.steps.
Local Abbreviation Q:=Double.ceiling.
Definition reserve r h:=Double.score r(steps 17 h).
Definition extra(w:env) r d h:=And(Le(w 5)(Q r))(Le(reserve r h)d).
Lemma bounded_extra w r d h:bounded(extra w r d h).
Proof. apply bounded_and;apply bounded_le. Qed.
Lemma extra_ren w r d h f:rename_formula f(extra w r d h)=
 extra(mapped(rename_term f)w)(rename_term f r)(rename_term f d)(rename_term f h).
Proof. reflexivity. Qed.
Lemma extra_sub w r d h s:subst_formula s(extra w r d h)=
 extra(mapped(subst_term s)w)(subst_term s r)(subst_term s d)(subst_term s h).
Proof. reflexivity. Qed.
Lemma left_steps n G r h:derives G(Eq(Double.score(steps n r)h)(steps n(Double.score r h))).
Proof.
 induction n as [|n ih];[apply eq_reflexivity|].
 eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ih].
Qed.
Lemma right_steps n G r h:derives G(Eq(Double.score r(steps n h))(steps (n*8)(Double.score r h))).
Proof.
 induction n as [|n ih];[apply eq_reflexivity|].
 eapply transitivity;[apply Double.step|].
 do 7 apply successor.
 eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ih].
Qed.
Theorem start G r h:le G(reserve r h)(Double.score(steps 136 r)h).
Proof.
 eapply right_equality;[|apply reflexive];eapply transitivity;[exact(right_steps 17 G r h)|apply symmetry,left_steps].
Qed.
Lemma after_lambda G r h j (pred:derives G(Eq h(Succ j))):le G(reserve(Succ r)j)(reserve r h).
Proof.
 eapply right_equality with(t:=steps 7(reserve(Succ r)j));[|apply Physical.steps_grow].
 apply symmetry;eapply transitivity;[unfold reserve;apply addition_right,multiplication_right;do 17 apply successor;exact pred|apply Double.step].
Qed.
Lemma after_application G r h j (pred:derives G(Eq h(Succ j))):le G(reserve r j)(reserve r h).
Proof.
 eapply transitive;[unfold reserve,Double.score;apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive|exact(after_lambda G r h j pred)].
Qed.
Lemma shell_room G d h j (pred:derives G(Eq h(Succ j))):
 le G(Q(steps 21(Budget.height d j)))(Q(Budget.height d h)).
Proof.
 apply Double.mono;eapply transitive;[|exact(Budget.descend _ _ _ _ pred)].
 eapply transitive;[apply Renewal.step_count with(j:=63);lia|].
 apply Physical.steps_mono;unfold Budget.height;apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive.
Qed.
Print Assumptions start.
Print Assumptions shell_room.
