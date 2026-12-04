(** Complete source-code induction constructs each bounded offset map and its original scope certificate in fixed carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentConstruction ArithmeticOffsetEnvironmentWitnesses ArithmeticOffsetEnvironmentSteps ArithmeticStrongInduction.
Module ArithmeticOffsetEnvironmentTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax.
Import ArithmeticOffsetEnvironmentSteps.ArithmeticOffsetEnvironmentSteps ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition point_step G P d E n k (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HP:derives G (before (property P d) E)) (HF:derives G (source_scoped P n k E)) : derives G (certificate P d n k E).
Proof.
 assert (BK:derives G (Le k (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 1 HF)).
 assert (BE:derives G (Le E (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 2 HF)).
 eapply cases;[|exact (source_model G P HM)|exact HF].
 split;[exact (empty_step G P d n k E HM HD BE)|].
 split;[exact (extension_step G P d n k E HM HD HP BK BE)|exact tt].
Defined.
Definition at_step G P d E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HP:derives G (before (property P d) E)) : derives G (at_code P d E).
Proof.
 pose proof (push 2 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 2 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply point_step;[relax PM|relax PD|relax PP|apply here].
Defined.
Definition all_total G P d (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P))) : derives G (All (property P d)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PD|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P d)) end.
 apply here.
Defined.
Definition map_total G P d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HF:derives G (source_scoped P n k E)) : derives G (certificate P d n k E).
Proof.
 pose proof (all_elim G _ E (all_total G P d HM HD)) as HP;rewrite property_inst in HP.
 exact (use_at G P d E n k HP HF).
Defined.
End ArithmeticOffsetEnvironmentTotality.
Print Assumptions ArithmeticOffsetEnvironmentTotality.all_total.
Print Assumptions ArithmeticOffsetEnvironmentTotality.map_total.
