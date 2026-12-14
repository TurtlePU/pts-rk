(** Derive the entire capacity schedule from the literal supplied tower.
    Every predecessor, intermediate digit and numerical bound is constructed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticOrderDifference
  ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments
  ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticEnvironmentBuilderBounds
  ArithmeticIdentityCapacity ArithmeticIdentityCapacityRows ArithmeticIdentityIterationSyntax.
Module ArithmeticIdentitySuppliedSchedule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax
  ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticIdentityCapacity.ArithmeticIdentityCapacity
  ArithmeticIdentityCapacityRows.ArithmeticIdentityCapacityRows ArithmeticIdentityIterationSyntax.ArithmeticIdentityIterationSyntax.
Definition introduce_previous G T b M i B j A (BJ:derives G (Le j M)) (BA:derives G (Le A M))
  (HE:derives G (Eq i (Succ j))) (HD:derives G (entry T b j A)) (HC:derives G (Le (limit A) B)) :
  derives G (growth T b M i B).
Proof.
  apply or_right;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>A|_=>j end)).
  - intros [|[|z]] Hz;try lia;assumption.
  - rewrite previous_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition successor_growth G h M b T i B j (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (HE:derives G (Eq i (Succ j)))
  (BJ:derives G (Le j M)) (HB:derives G (entry T b i B)) : derives G (growth T b M i B).
Proof.
  assert (JI:derives G (Le j i)) by
    (eapply right_equality;[apply symmetry;exact HE|apply successor_right,reflexive]).
  assert (HJ:derives G (Le (address j) h)) by
    (eapply transitive;[apply address_monotone;exact JI|exact HI]).
  pose proof (node_digits G T b M (address j) (segment_node G h M b T (address j) HS HJ)) as HD.
  unfold shift_term in HD;rewrite address_rename in HD.
  pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
  pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI;rewrite address_rename in PI.
  pose proof (renaming _ _ S HE) as PE;cbn [rename_formula rename_term] in PE.
  pose proof (renaming _ _ S BJ) as PJ;cbn [rename_formula] in PJ.
  pose proof (renaming _ _ S HB) as PB;rewrite entry_rename in PB.
  eapply ex_elim;[exact HD|].
  unfold shift_formula;rewrite growth_rename.
  eapply introduce_previous;
    [apply under;exact PJ|eapply and_left;apply here|apply under;exact PE|eapply and_right;apply here|].
  eapply successor_capacity;
    [apply under;exact PS|apply under;exact PI|apply under;exact PE|eapply and_right;apply here|apply under;exact PB].
Defined.
Definition positive_growth G h M b T i B (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (BI:derives G (Le i M))
  (HN:derives G (Le (Succ Zero) i)) (HB:derives G (entry T b i B)) : derives G (growth T b M i B).
Proof.
  pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
  pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI;rewrite address_rename in PI.
  pose proof (renaming _ _ S BI) as PB;cbn [rename_formula] in PB.
  pose proof (renaming _ _ S HB) as PD;rewrite entry_rename in PD.
  eapply ex_elim;[exact (ArithmeticOrderDifference.total G (Succ Zero) i HN)|].
  unfold shift_formula;rewrite growth_rename.
  match goal with |-derives ?C _=>assert (HE:derives C (Eq (shift_term i) (Succ (Var 0)))) by
    (eapply transitivity;[eapply and_right;apply here|];
     eapply transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]) end.
  eapply successor_growth;[apply under;exact PS|apply under;exact PI|exact HE| |apply under;exact PD].
  eapply transitive;[eapply and_left;apply here|apply under;exact PB].
Defined.
Definition checked_growth G h M b T i B (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (BI:derives G (Le i M))
  (HB:derives G (entry T b i B)) : derives G (growth T b M i B).
Proof.
  eapply or_elim;[exact (discrete G Zero i (zero G i))| |].
  - apply or_left,and_intro;[apply symmetry,here|].
    eapply initial_capacity;[apply under;exact HS|apply under;exact HI|apply symmetry,here|apply under;exact HB].
  - eapply positive_growth;[apply under;exact HS|apply under;exact HI|apply under;exact BI|apply here|apply under;exact HB].
Defined.
Definition checked_row G h M b T i (HS:derives G (segment h M b T))
  (HI:derives G (Le (address i) h)) (BI:derives G (Le i M)) : derives G (row T b M i).
Proof.
  pose proof (push 1 M G _ HS) as PS;unfold raise in PS;rewrite segment_rename in PS.
  pose proof (push 1 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI;rewrite address_rename in PI.
  pose proof (push 1 M G _ BI) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  apply all_intro,imp_intro,imp_intro.
  eapply checked_growth;[apply under;exact PS|apply under;exact PI|apply under;exact PB|apply here].
Defined.
Definition supplied_schedule G h M b T n (HS:derives G (segment h M b T))
  (HN:derives G (Le (address n) h)) : derives G (schedule T b M n).
Proof.
  assert (BN:derives G (Le n M)) by
    (eapply transitive;[eapply transitive;[apply address_source|exact HN]|eapply and_left;exact HS]).
  pose proof (push 1 n G _ HS) as PS;unfold raise in PS;rewrite segment_rename in PS.
  pose proof (push 1 n G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN;rewrite address_rename in PN.
  pose proof (push 1 n G _ BN) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  apply all_intro,imp_intro;eapply checked_row;[exact PS| |].
  - eapply transitive;[apply address_monotone,here|exact PN].
  - eapply transitive;[apply here|exact PB].
Defined.
End ArithmeticIdentitySuppliedSchedule.
Print Assumptions ArithmeticIdentitySuppliedSchedule.supplied_schedule.
