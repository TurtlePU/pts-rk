(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions.
Module ArithmeticIteratedEnvironmentConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition after_append G P d n k E M I L (HM:derives G (mapped P d E M)) (HI:derives G (identity P d I))
 (SM:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvScope) [Add n d;k;M]))
 (HA:derives G (appended P M I L)) (HS:derives G (scoped P (Add n d) (Add k d) L)) : derives G (certificate P d n k E).
Proof.
 eapply introduce;[| |exact HS].
 - apply reflects;exact (field_bound G (append_table P) (Succ (append_bound P)) Lookup [M;I;L] 2 HA).
 - eapply represent;[| |exact HM|exact HI|exact HA].
   + apply reflects;exact (field_bound G (completion_worker P) (Succ (completion_bound P)) (slot EnvScope) [Add n d;k;M] 2 SM).
   + apply reflects;exact (field_bound G (completion_worker P) (Succ (completion_bound P)) (slot Identity) [d;I] 1 HI).
Defined.
Definition from_parts G P d n k E M I (HM:derives G (conditions P))
 (HF:derives G (mapped P d E M)) (HI:derives G (identity P d I))
 (SM:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvScope) [Add n d;k;M]))
 (SI:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvScope) [Add n d;d;I])) : derives G (certificate P d n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite mapped_rename in PF.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite identity_rename in PI.
 pose proof (renaming _ _ Datatypes.S SM) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticEnvironmentAppendTotality.append_total G (append_parameters P) k M (Add n d) d I (append_conditions G P HM) SM SI)|].
 unfold shift_formula;rewrite certificate_rename.
 eapply after_append;[relax PF|relax PI|relax PS| |].
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition from_map G P d n k E M (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HE:derives G (source_scoped P n k E)) (HF:derives G (mapped P d E M))
 (SM:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvScope) [Add n d;k;M])) : derives G (certificate P d n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite mapped_rename in PF.
 pose proof (renaming _ _ Datatypes.S SM) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentIdentity.construct G P n k E d HM HD HE)|].
 unfold shift_formula;rewrite certificate_rename.
 eapply from_parts;[relax PM|relax PF| |relax PS|].
 - eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_left;eapply and_right;apply here.
Defined.
Definition construct G P d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HE:derives G (source_scoped P n k E)) : derives G (certificate P d n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite source_scoped_rename in PE.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (offset_parameters P) d n k E (offset_conditions G P HM) HD HE)|].
 unfold shift_formula;rewrite certificate_rename.
 eapply from_map;[relax PM|relax PD|relax PE| |].
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticIteratedEnvironmentConstruction.
Print Assumptions ArithmeticIteratedEnvironmentConstruction.construct.
