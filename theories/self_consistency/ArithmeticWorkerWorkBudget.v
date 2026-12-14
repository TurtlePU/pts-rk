(** Four-way exponential slack for counting literal worker calls in EA.
    All three worker phases are successors, so a common predecessor budget
    bounds every recursive call without subtraction or a maximum operator. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticExponentLaws.
Module ArithmeticWorkerWorkBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.

Definition budget p:=Exp (Add p p).
Lemma budget_rename p f : rename_term f (budget p)=budget (rename_term f p).
Proof. reflexivity. Qed.
Lemma budget_subst p f : subst_term f (budget p)=budget (subst_term f p).
Proof. reflexivity. Qed.
Definition monotone G p q (H:derives G (Le p q)) : derives G (Le (budget p) (budget q)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticAdditionOrder.monotone;exact H. Defined.
Definition positive G p : derives G (Le (Succ Zero) (budget p)).
Proof. apply ArithmeticDigitBounds.positive. Defined.
Definition four_step G p : derives G (Eq (budget (Succ p))
 (Add (Add (budget p) (budget p)) (Add (budget p) (budget p)))).
Proof.
 unfold budget;eapply ArithmeticEquality.transitivity;[apply exponential,double_successor|].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,exponent_successor|].
 apply addition;apply arithmetic,exponent_successor.
Defined.
Definition branching G p a b c (HA:derives G (Le a (budget p)))
 (HB:derives G (Le b (budget p))) (HC:derives G (Le c (budget p))) :
 derives G (Le (Succ (Add (Add a b) c)) (budget (Succ p))).
Proof.
 eapply right_equality;[apply symmetry,four_step|].
 eapply left_equality.
 - eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticExponentLaws.addition_one|].
   apply arithmetic,addition_successor.
 - apply ArithmeticAdditionOrder.monotone.
   + apply ArithmeticAdditionOrder.monotone;[exact HA|exact HB].
   + apply ArithmeticAdditionOrder.monotone;[exact HC|apply positive].
Defined.
Definition prior G p q a (HQ:derives G (Le (Succ q) (Succ p)))
 (HA:derives G (Le a (budget q))) : derives G (Le a (budget p)).
Proof. eapply transitive;[exact HA|apply monotone,reflects;exact HQ]. Defined.
End ArithmeticWorkerWorkBudget.
