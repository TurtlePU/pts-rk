(** Actual EA totality of scoped identity environments on the supplied tower
    domain. The 45*(n+1) row budget includes both finite least-model constructions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTableDigits ArithmeticBoundedDigits
  ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticIdentityCapacity ArithmeticIdentityModelSyntax
  ArithmeticIdentityIteration ArithmeticIdentitySuppliedSchedule.
Module ArithmeticIdentityEnvironmentTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax
  ArithmeticIdentityCapacity.ArithmeticIdentityCapacity ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax.
Definition total n:=Ex (package (Var 0) (shift_term n)).
Lemma total_rename n f : rename_formula f (total n)=total (rename_term f n).
Proof. unfold total;cbn [rename_formula];rewrite package_rename;cbn [rename_term];rewrite rename_shift;reflexivity. Qed.
Lemma total_subst n s : subst_formula s (total n)=total (subst_term s n).
Proof. unfold total;cbn [subst_formula];rewrite package_subst;cbn [subst_term];rewrite lift_shift;reflexivity. Qed.
Definition package_at G h M b T n B (HS:derives G (segment h M b T))
  (HN:derives G (Le (address n) h)) (HD:derives G (entry T b n B)) : derives G (package B n).
Proof.
  eapply ArithmeticIdentityIteration.identity_at;
    [exact (ArithmeticIdentitySuppliedSchedule.supplied_schedule G h M b T n HS HN)|apply reflexive| |exact HD].
  eapply and_left;eapply node_value;[eapply segment_node;[exact HS|exact HN]|exact HD].
Defined.
Definition total_from_segment G h M b T n (HS:derives G (segment h M b T))
  (HN:derives G (Le (address n) h)) : derives G (total n).
Proof.
  pose proof (node_digits G T b M (address n) (segment_node G h M b T (address n) HS HN)) as HD.
  unfold shift_term in HD;rewrite address_rename in HD.
  pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
  pose proof (renaming _ _ S HN) as PN;cbn [rename_formula] in PN;rewrite address_rename in PN.
  eapply ex_elim;[exact HD|].
  unfold shift_formula;rewrite total_rename.
  apply (ex_intro _ _ (Var 0)).
  unfold inst;rewrite package_subst;cbn [subst_term replace_zero];rewrite instantiate_shift_term.
  eapply package_at;[apply under;exact PS|apply under;exact PN|eapply and_right;apply here].
Defined.
Definition supplied_total G n (HA:derives G (available (address n))) : derives G (total n).
Proof.
  eapply ex_elim;[exact HA|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  unfold shift_formula;rewrite !total_rename,!rename_term_comp.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HS end.
  unfold up3 in HS;rewrite address_rename in HS.
  eapply total_from_segment;[exact HS|apply reflexive].
Defined.
Definition universal : derives [] (All (Imp (available (address (Var 0))) (total (Var 0)))).
Proof. apply all_intro,imp_intro,supplied_total,here. Defined.
End ArithmeticIdentityEnvironmentTotality.
Print Assumptions ArithmeticIdentityEnvironmentTotality.package_at.
Print Assumptions ArithmeticIdentityEnvironmentTotality.supplied_total.
Print Assumptions ArithmeticIdentityEnvironmentTotality.universal.
