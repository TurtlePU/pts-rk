(** A bounded EA ranking for the three literal hereditary worker operations.
    The only beta premise is the actual source carrier's body-code bound. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticMultiplicationLaws.
Module ArithmeticWorkerWorkPhase.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.

Definition stride V:=Succ (Succ (Succ V)).
Definition base V r:=Mul r (stride V).
Definition replacement V r t:=Succ (Succ (Add (base V r) t)).
Definition application V r:=Succ (base V r).
Definition substitution V r t:=Succ (replacement V r t).
Definition ceiling V:=substitution V V V.
Lemma replacement_rename V r t f : rename_term f (replacement V r t)=
 replacement (rename_term f V) (rename_term f r) (rename_term f t).
Proof. reflexivity. Qed.
Lemma application_rename V r f : rename_term f (application V r)=application (rename_term f V) (rename_term f r).
Proof. reflexivity. Qed.
Lemma substitution_rename V r t f : rename_term f (substitution V r t)=
 substitution (rename_term f V) (rename_term f r) (rename_term f t).
Proof. reflexivity. Qed.
Lemma replacement_subst V r t f : subst_term f (replacement V r t)=
 replacement (subst_term f V) (subst_term f r) (subst_term f t).
Proof. reflexivity. Qed.
Lemma application_subst V r f : subst_term f (application V r)=application (subst_term f V) (subst_term f r).
Proof. reflexivity. Qed.
Lemma substitution_subst V r t f : subst_term f (substitution V r t)=
 substitution (subst_term f V) (subst_term f r) (subst_term f t).
Proof. reflexivity. Qed.
Definition child G V r t u (HU:derives G (Le (Succ u) t)) :
 derives G (Le (Succ (replacement V r u)) (replacement V r t)).
Proof.
 do 2 apply successor_monotone.
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone;exact HU.
Defined.
Definition callback G V r t : derives G (Le (Succ (application V r)) (replacement V r t)).
Proof. do 2 apply successor_monotone;apply extend_right. Defined.
Definition specialized G V r t : derives G (Le (Succ (replacement V r t)) (substitution V r t)).
Proof. apply reflexive. Defined.
Definition beta_equation G V r : derives G (Eq (application V (Succ r))
 (Succ (Succ (Succ (Succ (Add (base V r) V)))))).
Proof.
 unfold application,base,stride.
 eapply ArithmeticEquality.transitivity;[apply successor,ArithmeticMultiplicationLaws.successor_left|].
 apply successor.
 do 3 (eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor]).
 apply eq_reflexivity.
Defined.
Definition beta G V r t (HT:derives G (Le t V)) :
 derives G (Le (Succ (substitution V r t)) (application V (Succ r))).
Proof.
 eapply right_equality;[apply symmetry,beta_equation|].
 do 4 apply successor_monotone;apply ArithmeticAdditionOrder.right_monotone;exact HT.
Defined.
Definition replacement_monotone G V r q t u (HR:derives G (Le r q)) (HT:derives G (Le t u)) :
 derives G (Le (replacement V r t) (replacement V q u)).
Proof.
 do 2 apply successor_monotone;apply ArithmeticAdditionOrder.monotone;
 [apply ArithmeticProductComparison.left_monotone;exact HR|exact HT].
Defined.
Definition replacement_bound G V r t (HR:derives G (Le r V)) (HT:derives G (Le t V)) :
 derives G (Le (replacement V r t) (ceiling V)).
Proof. apply successor_right;apply replacement_monotone;assumption. Defined.
Definition application_bound G V r (HR:derives G (Le r V)) :
 derives G (Le (application V r) (ceiling V)).
Proof.
 eapply transitive;[apply successor_right,successor_right,successor_monotone,extend_right|].
 apply successor_monotone,replacement_monotone;[exact HR|apply reflexive].
Defined.
Definition substitution_bound G V r t (HR:derives G (Le r V)) (HT:derives G (Le t V)) :
 derives G (Le (substitution V r t) (ceiling V)).
Proof. apply successor_monotone,replacement_monotone;assumption. Defined.
End ArithmeticWorkerWorkPhase.
