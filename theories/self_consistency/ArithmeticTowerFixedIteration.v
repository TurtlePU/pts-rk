(** Fixed-length traversals of the actual supplied tower. Intermediate digits
    are recovered from its bounded rows; they are not extra premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticAdditionOrder ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerRowValues ArithmeticTermTowerBounds.
Module ArithmeticTowerFixedIteration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Fixpoint advance k i:=match k with 0=>i|S k=>Succ (advance k i) end.
Lemma advance_rename k i f : rename_term f (advance k i)=advance k (rename_term f i).
Proof. induction k;cbn [advance rename_term];rewrite ?IHk;reflexivity. Qed.
Lemma advance_subst k i s : subst_term s (advance k i)=advance k (subst_term s i).
Proof. induction k;cbn [advance subst_term];rewrite ?IHk;reflexivity. Qed.
Lemma advance_zero k : advance k Zero=numeral k.
Proof. induction k;cbn [advance numeral];rewrite ?IHk;reflexivity. Qed.
Definition advance_add k : forall G i,derives G (Eq (advance k i) (Add i (numeral k))).
Proof.
  induction k;intros G i;[apply symmetry;apply arithmetic,addition_zero|].
  eapply transitivity;[apply successor,IHk|apply symmetry;apply arithmetic,addition_successor].
Defined.
Definition iterate_equal k : forall G a b,derives G (Eq a b)->derives G (Eq (iterate k a) (iterate k b)).
Proof. induction k;intros;[assumption|apply exponential,IHk;assumption]. Defined.
Definition repeated k : forall G h M b T i v a,
  derives G (segment h M b T)->derives G (Le (advance k i) h)->
  derives G (digitF T b (advance k i) v)->derives G (digitF T b i a)->
  derives G (Eq v (iterate k a)).
Proof.
  induction k;intros G h M b T i v a HS HI HV HA.
  - exact (digit_unique G T b i v a HV HA).
  - assert (HJ:derives G (Le (advance k i) h)) by (apply forget_successor;exact HI).
    pose proof (node_digits G T b M (advance k i) (segment_node G h M b T (advance k i) HS HJ)) as HD.
    unfold shift_term in HD;rewrite advance_rename in HD.
    pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
    pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI;rewrite advance_rename in PI.
    pose proof (renaming _ _ S HJ) as PJ;cbn [rename_formula] in PJ;rewrite advance_rename in PJ.
    pose proof (renaming _ _ S HV) as PV;rewrite bounded_digit_rename,advance_rename in PV.
    pose proof (renaming _ _ S HA) as PA;rewrite bounded_digit_rename in PA.
    eapply ex_elim;[exact HD|].
    unfold shift_formula;cbn [rename_formula];rewrite iterate_rename;cbn [iterate].
    eapply transitivity.
    + eapply ArithmeticTowerRowValues.successor;
        [apply under;exact PS|apply under;exact PI|apply under;exact PV|eapply and_right;apply here].
    + apply exponential;eapply IHk;
        [apply under;exact PS|apply under;exact PJ|eapply and_right;apply here|apply under;exact PA].
Defined.
Definition from_zero k G h M b T v (HS:derives G (segment h M b T))
  (HI:derives G (Le (numeral k) h)) (HV:derives G (digitF T b (numeral k) v)) :
  derives G (Eq v (iterate k two)).
Proof.
  pose proof (node_digits G T b M Zero (segment_node G h M b T Zero HS (zero G h))) as HD.
  pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
  pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI;rewrite numeral_rename in PI.
  pose proof (renaming _ _ S HV) as PV;rewrite bounded_digit_rename,numeral_rename in PV.
  eapply ex_elim;[exact HD|].
  unfold shift_formula;cbn [rename_formula];rewrite iterate_rename;cbn [rename_term two].
  eapply transitivity.
  - eapply (repeated k);[apply under;exact PS|rewrite advance_zero;apply under;exact PI|
      rewrite advance_zero;apply under;exact PV|eapply and_right;apply here].
  - apply iterate_equal;eapply ArithmeticTowerRowValues.initial;[apply under;exact PS|eapply and_right;apply here].
Defined.
End ArithmeticTowerFixedIteration.
Print Assumptions ArithmeticTowerFixedIteration.repeated.
Print Assumptions ArithmeticTowerFixedIteration.from_zero.
