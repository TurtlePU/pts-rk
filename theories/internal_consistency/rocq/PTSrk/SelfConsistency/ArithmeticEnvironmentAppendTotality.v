(** Complete source-code induction constructs append and original output scope from both input scopes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticEnvironmentAppendConstruction ArithmeticEnvironmentAppendWitnesses ArithmeticEnvironmentAppendSteps ArithmeticStrongInduction.
Module ArithmeticEnvironmentAppendTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax.
Import ArithmeticEnvironmentAppendSteps.ArithmeticEnvironmentAppendSteps ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition point_step G P l E I n k (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HP:derives G (before (property P l E) I)) (HI:derives G (source_scoped P n k I)) : derives G (certificate P l E n k I).
Proof.
 assert (BK:derives G (Le k (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;I] 1 HI)).
 assert (BI:derives G (Le I (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;I] 2 HI)).
 eapply cases;[|exact (source_model G P HM)|exact HI].
 split;[exact (empty_step G P l E n k I HM HE BI)|].
 split;[exact (extension_step G P l E n k I HM HE HP BK BI)|exact tt].
Defined.
Definition at_step G P l E I (HM:derives G (conditions P)) (HP:derives G (before (property P l E) I)) : derives G (at_code P l E I).
Proof.
 pose proof (push 2 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PM|apply under,here|relax PP|apply here].
Defined.
Definition all_total G P l E (HM:derives G (conditions P)) : derives G (All (property P l E)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P l E)) end;apply here.
Defined.
Definition append_total G P l E n k I (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HI:derives G (source_scoped P n k I)) : derives G (certificate P l E n k I).
Proof. pose proof (all_elim G _ I (all_total G P l E HM)) as HP;rewrite property_inst in HP;exact (use_at G P l E I n k HP HE HI). Defined.
End ArithmeticEnvironmentAppendTotality.
Print Assumptions ArithmeticEnvironmentAppendTotality.all_total.
Print Assumptions ArithmeticEnvironmentAppendTotality.append_total.
