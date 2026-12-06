(** EA compares every digit of an actually supplied tower to the ordinary exponent of its index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds
  ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerRowValues ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyRows.
Module ArithmeticTowerDigitGrowth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.

Import ArithmeticWorkerBodyRows.ArithmeticWorkerBodyRows.
Definition next_above G h M b T i (HS:derives G (segment h M b T)) (HI:derives G (Le (Succ i) h))
  (A:derives G (above T b M i (Exp i))) : derives G (above T b M (Succ i) (Exp (Succ i))).
Proof.
 pose proof (renaming _ _ S HS) as P;rewrite segment_rename in P.
 pose proof (renaming _ _ S HI) as J;cbn [rename_formula rename_term] in J.
 pose proof (renaming _ _ S A) as PA;rewrite above_rename in PA.
 eapply ex_elim;[exact (node_digits G T b M (Succ i) (segment_node G h M b T _ HS HI))|].
 unfold shift_formula;rewrite above_rename;cbn [rename_term].
 eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|eapply and_right;apply here|].
 pose proof (renaming _ _ S P) as PP;rewrite segment_rename in PP.
 pose proof (renaming _ _ S J) as JJ;cbn [rename_formula rename_term] in JJ.
 match goal with |-derives (?F::?C) _=>pose proof (renaming _ _ S (and_right _ _ _ (here C F))) as PV end.
 rewrite bounded_digit_rename in PV;cbn [rename_term] in PV.
 eapply ex_elim;[apply under;exact PA|];unfold shift_formula;cbn [rename_formula rename_term].
 eapply right_equality;[apply symmetry;eapply ArithmeticTowerRowValues.successor;[do 2 apply under;exact PP|do 2 apply under;exact JJ|apply under;exact PV|eapply and_left;eapply and_right;apply here]|].
 apply ArithmeticExponentLaws.monotone;eapply transitive;[apply ArithmeticExponentLaws.lower|eapply and_right;eapply and_right;apply here].
Defined.
Definition row h M b T i:=Imp (Le i h) (above T b M i (Exp i)).
Definition property h M b T:=row (shift_term h) (shift_term M) (shift_term b) (shift_term T) (Var 0).
Lemma row_subst h M b T i s : subst_formula s (row h M b T i)=
 row (subst_term s h) (subst_term s M) (subst_term s b) (subst_term s T) (subst_term s i).
Proof. unfold row;cbn [subst_formula];rewrite above_subst;reflexivity. Qed.
Lemma row_inst h M b T i : inst i (property h M b T)=row h M b T i.
Proof. unfold inst,property;rewrite row_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next h M b T : subst_formula next_subst (property h M b T)=row (shift_term h) (shift_term M) (shift_term b) (shift_term T) (Succ (Var 0)).
Proof. unfold property;rewrite row_subst,!next_shift;reflexivity. Qed.
Definition initial G h M b T (HS:derives G (segment h M b T)) : derives G (above T b M Zero (Exp Zero)).
Proof.
 pose proof (renaming _ _ S HS) as P;rewrite segment_rename in P.
 eapply ex_elim;[exact (node_digits G T b M Zero (segment_node G h M b T _ HS (zero _ _)))|].
 unfold shift_formula;rewrite above_rename;eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|eapply and_right;apply here|].
 eapply right_equality;[apply symmetry;eapply ArithmeticTowerRowValues.initial;[apply under;exact P|eapply and_right;apply here]|].
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_zero|apply successor_monotone,zero].
Defined.
Definition all_digits G h M b T (HS:derives G (segment h M b T)) : derives G (All (property h M b T)).
Proof.
 apply induct;[apply bounded_imp;[constructor|apply above_bounded]|rewrite row_inst;apply imp_intro;apply under;exact (initial _ _ _ _ _ HS)|].
 pose proof (renaming _ _ S HS) as P;rewrite segment_rename in P.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply next_above;[do 2 apply under;exact P|apply here|eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,here]].
Defined.
Theorem lower G h M b T i (HS:derives G (segment h M b T)) (L:derives G (Le i h)) : derives G (above T b M i (Exp i)).
Proof. pose proof (all_elim _ _ i (all_digits G h M b T HS)) as Q;rewrite row_inst in Q;eapply imp_elim;[exact Q|exact L]. Qed.
End ArithmeticTowerDigitGrowth.
Print Assumptions ArithmeticTowerDigitGrowth.lower.
