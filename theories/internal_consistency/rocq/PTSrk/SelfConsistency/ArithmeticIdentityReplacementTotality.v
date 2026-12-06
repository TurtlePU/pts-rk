(** Complete bounded source-code induction constructs the literal
    hereditary Replace fact on every normal input under an actual identity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceSteps.
Module ArithmeticIdentityReplacementTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax.
Definition point_step G q P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) t)) (HN:derives G (normal q P n t)) (HI:derives G (identity P n E)) :
  derives G (result P r n E t).
Proof. destruct q;[exact (ArithmeticIdentityReplaceSteps.normal_step G P r n E t HM HR HP HN HI)|
  exact (ArithmeticIdentityReplaceSteps.atomic_step G P r n E t HM HR HP HN HI)]. Defined.
Definition at_step G q P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) :
  derives G (at_code q P t).
Proof.
  pose proof (push 3 (syntax_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 3 (syntax_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply (point_step _ q);[relax PM| |relax PP|apply under,here|apply here].
  relax (variable_bound 3 (syntax_bound P) G 2 ltac:(lia)).
Defined.
Definition all_replacements G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C (before (property (rename_parameters S P)) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
  apply and_intro;eapply at_step;[relax PM|exact HP|relax PM|exact HP].
Defined.
Definition replace_identity G q P r n E t (HM:derives G (conditions P))
  (HR:derives G (Le r (syntax_bound P))) (HN:derives G (normal q P n t)) (HI:derives G (identity P n E)) :
  derives G (result P r n E t).
Proof.
  pose proof (all_elim G _ t (all_replacements G P HM)) as H;rewrite property_inst in H.
  eapply (use_at _ q);[exact HM| |exact HR|exact HN|exact HI].
  destruct q;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)].
Defined.
End ArithmeticIdentityReplacementTotality.
Print Assumptions ArithmeticIdentityReplacementTotality.all_replacements.
Print Assumptions ArithmeticIdentityReplacementTotality.replace_identity.
