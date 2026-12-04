(** Bounded induction constructs every identity in an actual numerical capacity
    schedule. Both least models are constructed at each stage. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits
  ArithmeticEnvironmentBuilderBounds ArithmeticIdentityModelSyntax ArithmeticIdentityModelConstruction
  ArithmeticIdentityIterationSyntax ArithmeticIdentityCapacity.
Module ArithmeticIdentityIteration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds
  ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax ArithmeticIdentityIterationSyntax.ArithmeticIdentityIterationSyntax
  ArithmeticIdentityCapacity.ArithmeticIdentityCapacity.
Definition previous_value G T b M h i B j A
  (HP:derives G (before (property T b M h) i)) (HI:derives G (Le i h))
  (BA:derives G (Le A M)) (HE:derives G (Eq i (Succ j)))
  (HD:derives G (entry T b j A)) (HC:derives G (Le (limit A) B)) : derives G (package B i).
Proof.
  assert (HJ:derives G (Le (Succ j) i)) by (eapply right_equality;[apply symmetry;exact HE|apply reflexive]).
  assert (HH:derives G (Le j h)) by
    (eapply transitive;[eapply transitive;[apply successor_right,reflexive|exact HJ]|exact HI]).
  eapply index_equal;[apply symmetry;exact HE|].
  eapply ArithmeticIdentityModelConstruction.successor;[exact HC|].
  exact (use_point G T b M h j A (prior_value G T b M h i j HP HJ) HH BA HD).
Defined.
Definition previous_branch G T b M h i B
  (HP:derives G (before (property T b M h) i)) (HI:derives G (Le i h))
  (HG:derives G (exists_block 2 M (previous (up 2 T) (up 2 b) (up 2 i) (up 2 B) (Var 1) (Var 0)))) :
  derives G (package B i).
Proof.
  pose proof (push 2 M G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 2 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HG].
  unfold raise;rewrite package_rename.
  eapply previous_value;
    [apply under;exact PP|apply under;exact PI|apply under;exact (variable_bound 2 M G 0 ltac:(cbn;lia))|
     eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
     eapply and_right;eapply and_right;apply here].
Defined.
Definition growth_value G T b M h i B
  (HP:derives G (before (property T b M h) i)) (HI:derives G (Le i h))
  (HG:derives G (growth T b M i B)) : derives G (package B i).
Proof.
  eapply or_elim;[exact HG| |].
  - eapply index_equal;[apply symmetry;eapply and_left;apply here|].
    apply ArithmeticIdentityModelConstruction.empty;eapply and_right;apply here.
  - eapply previous_branch;[apply under;exact HP|apply under;exact HI|apply here].
Defined.
Definition at_step G T b M h i (HS:derives G (schedule T b M h))
  (HP:derives G (before (property T b M h) i)) (HI:derives G (Le i h)) : derives G (at_code T b M i).
Proof.
  pose proof (push 1 M G _ HS) as PS;unfold raise in PS;rewrite schedule_rename in PS.
  pose proof (push 1 M G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 1 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  apply all_intro,imp_intro,imp_intro.
  eapply growth_value;[apply under;exact PP|apply under;exact PI|].
  eapply use_schedule;[apply under;exact PS|apply under;exact PI|apply under,here|apply here].
Defined.
Definition point_step G T b M h i (HS:derives G (schedule T b M h))
  (HP:derives G (before (property T b M h) i)) : derives G (point T b M h i).
Proof. apply imp_intro;eapply at_step;[apply under;exact HS|apply under;exact HP|apply here]. Defined.
Definition all_packages G T b M h (HS:derives G (schedule T b M h)) :
  derives G (All (property T b M h)).
Proof.
  apply course_of_values;[apply point_bounded|].
  pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite schedule_rename in PS.
  apply all_intro,imp_intro;eapply point_step;[apply under;exact PS|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property T b M h)) end.
  apply here.
Defined.
Definition identity_at G T b M h i B (HS:derives G (schedule T b M h))
  (HI:derives G (Le i h)) (HB:derives G (Le B M)) (HD:derives G (entry T b i B)) :
  derives G (package B i).
Proof.
  pose proof (all_elim G _ i (all_packages G T b M h HS)) as HP;rewrite property_inst in HP.
  exact (use_point G T b M h i B HP HI HB HD).
Defined.
End ArithmeticIdentityIteration.
Print Assumptions ArithmeticIdentityIteration.all_packages.
Print Assumptions ArithmeticIdentityIteration.identity_at.
