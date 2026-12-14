(** Derived budget composition and witness bounds for recursive worker calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCheckerFacts ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkPhase
 ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.
Module ArithmeticWorkerWorkRecursion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram
 ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget
 ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax.

Definition core op V xs:=match op with
 |Replace=>Succ (Add (ArithmeticWorkerWorkPhase.base V (nth 0 xs Zero)) (nth 3 xs Zero))
 |Apply=>ArithmeticWorkerWorkPhase.base V (nth 0 xs Zero)
 |Substitute=>ArithmeticWorkerWorkPhase.replacement V (nth 0 xs Zero) (nth 3 xs Zero) end.
Lemma phase_successor op V xs : phase op V xs=Succ (core op V xs).
Proof. destruct op;reflexivity. Qed.
Definition count_field G U T op xs w (HF:derives G (fact T (Succ U) op xs w)) : derives G (Le w U).
Proof.
 pose proof (ArithmeticCheckerFacts.field_bound G T (Succ U) (slot op) (xs++[w]) (length xs) HF) as H.
 rewrite app_nth2,Nat.sub_diag in H by lia;apply reflects;exact H.
Defined.
Definition one_call G p q a (HQ:derives G (Le (Succ q) (Succ p)))
 (HA:derives G (Le a (budget q))) : derives G (Le (Succ a) (budget (Succ p))).
Proof.
 eapply left_equality.
 - apply successor;eapply ArithmeticEquality.transitivity;
   [apply arithmetic,addition_zero|apply arithmetic,addition_zero].
 - apply (branching G p a Zero Zero);[eapply ArithmeticWorkerWorkBudget.prior;[exact HQ|exact HA]|apply zero|apply zero].
Defined.
Definition two_calls G p q r a b (HQ:derives G (Le (Succ q) (Succ p)))
 (HR:derives G (Le (Succ r) (Succ p))) (HA:derives G (Le a (budget q)))
 (HB:derives G (Le b (budget r))) : derives G (Le (Succ (Add a b)) (budget (Succ p))).
Proof.
 eapply left_equality;[apply successor,arithmetic,addition_zero|].
 apply (branching G p a b Zero);
 [eapply ArithmeticWorkerWorkBudget.prior;[exact HQ|exact HA]|
  eapply ArithmeticWorkerWorkBudget.prior;[exact HR|exact HB]|apply zero].
Defined.
Definition three_calls G p q r s a b c (HQ:derives G (Le (Succ q) (Succ p)))
 (HR:derives G (Le (Succ r) (Succ p))) (HS:derives G (Le (Succ s) (Succ p)))
 (HA:derives G (Le a (budget q))) (HB:derives G (Le b (budget r))) (HC:derives G (Le c (budget s))) :
 derives G (Le (Succ (Add (Add a b) c)) (budget (Succ p))).
Proof. apply branching;
 [eapply ArithmeticWorkerWorkBudget.prior;[exact HQ|exact HA]|
  eapply ArithmeticWorkerWorkBudget.prior;[exact HR|exact HB]|
  eapply ArithmeticWorkerWorkBudget.prior;[exact HS|exact HC]]. Defined.
End ArithmeticWorkerWorkRecursion.
