(** Every accepted context insertion has a cutoff at most its original
    length. Complete induction discharges the recursive context case. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainDeductions ArithmeticStrongInduction
  ArithmeticQuantifierBlocks ArithmeticContextInsertionRules ArithmeticContextInsertionViews ArithmeticContextInsertionCutoffSyntax.
Module ArithmeticContextInsertionCutoff.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticContextInsertionSyntax.ArithmeticContextInsertionSyntax ArithmeticContextInsertionViews.ArithmeticContextInsertionViews
  ArithmeticContextInsertionCutoffSyntax.ArithmeticContextInsertionCutoffSyntax.
Definition point_step G V S m T n I i D k E (HM:derives G (model V S m T n I (Succ V)))
  (HP:derives G (before (property V I (Succ V)) D))
  (HF:derives G (insertion I (Succ V) i D k E)) : derives G (Le k i).
Proof.
  pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  eapply ArithmeticContextInsertionRules.cases;[exact HM|exact HF| |].
  - unfold raise;cbn [rename_formula].
    match goal with |-derives ?C _=>pose proof (base_argument C T n i D k E 2 (here _ _)) as HK end.
    cbn [base_arguments nth] in HK;eapply left_equality;[exact HK|apply zero].
  - unfold raise;cbn [rename_formula].
    match goal with |-derives ?C _=>
      pose proof (lift_argument C S m I (Succ V) i D k E 0 (here _ _)) as HN;
      pose proof (lift_argument C S m I (Succ V) i D k E 1 (here _ _)) as HD;
      pose proof (lift_argument C S m I (Succ V) i D k E 2 (here _ _)) as HK
    end.
    cbn [lift_arguments nth] in HN,HD,HK.
    eapply left_equality;[exact HK|].
    eapply right_equality;[exact HN|apply successor_monotone].
    eapply prior;[apply under;exact PP| |eapply and_left;eapply and_right;apply here].
    eapply right_equality;[exact HD|apply first_bound].
Defined.
Definition at_step G V S m T n I D (HM:derives G (model V S m T n I (Succ V)))
  (HP:derives G (before (property V I (Succ V)) D)) : derives G (at_code V I (Succ V) D).
Proof.
  pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_cutoffs G V S m T n I (HM:derives G (model V S m T n I (Succ V))) :
  derives G (All (property V I (Succ V))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V I (Succ V))) end.
  apply here.
Defined.
Definition cutoff G V S m T n I i D k E (HM:derives G (model V S m T n I (Succ V)))
  (HF:derives G (insertion I (Succ V) i D k E)) : derives G (Le k i).
Proof.
  pose proof (all_elim G _ D (all_cutoffs G V S m T n I HM)) as H;rewrite property_inst in H.
  exact (use_at G V I D i k E H HF).
Defined.
End ArithmeticContextInsertionCutoff.
Print Assumptions ArithmeticContextInsertionCutoff.all_cutoffs.
Print Assumptions ArithmeticContextInsertionCutoff.cutoff.
