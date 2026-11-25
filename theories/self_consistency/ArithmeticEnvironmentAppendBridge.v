(** Construct shifted append outputs with original scope and envelopes, and close the universal EA deductions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds ArithmeticEnvironmentAppendShiftSyntax ArithmeticEnvironmentAppendView ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticHereditaryConstructors ArithmeticEnvironmentAppendShiftNodes ArithmeticEnvironmentAppendShift ArithmeticEnvironmentAppendTotality ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticAdditionCancellation.
Module ArithmeticEnvironmentAppendBridge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Import ArithmeticEnvironmentAppendShiftSyntax.ArithmeticEnvironmentAppendShiftSyntax.
Import ArithmeticEnvironmentAppendShiftNodes.ArithmeticEnvironmentAppendShiftNodes.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition result P l Q n k J F:=BEx (Exp (exponent (source_bound P) J))
 (And (output (rename_parameters Datatypes.S P) (shift_term l) (shift_term Q) (shift_term n) (shift_term k) (shift_term J) (Var 0))
 (envshift (rename_parameters Datatypes.S P) (shift_term F) (Var 0))).
Lemma result_bounded P l Q n k J F : bounded (result P l Q n k J F).
Proof. apply bounded_ex,bounded_and;[apply output_bounded|apply fact_bounded]. Qed.
Lemma result_rename P l Q n k J F f : rename_formula f (result P l Q n k J F)=result (rename_parameters f P) (rename_term f l) (rename_term f Q) (rename_term f n) (rename_term f k) (rename_term f J) (rename_term f F).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,output_rename,envshift_rename,?rename_shift,parameters_shift;cbn [rename_term lift_rename];rewrite ?exponent_rename,?rename_shift;reflexivity. Qed.
Definition introduce G P l Q n k J F H (HO:derives G (output P l Q n k J H)) (HS:derives G (envshift P F H)) : derives G (result P l Q n k J F).
Proof.
 apply (ex_intro _ _ H);cbn [inst subst_formula subst_term replace_zero];rewrite output_subst,envshift_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|eapply and_left;exact HO]|apply and_intro;assumption].
Defined.
Definition construct_shifted G P l E I F Q n k J (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HE:derives G (source_scoped P n l Q)) (HJ:derives G (source_scoped P n k J))
 (HF:derives G (appended P E I F)) (HLeft:derives G (envshift P E Q)) (HY:derives G (envshift P I J)) : derives G (result P l Q n k J F).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite appended_rename in PF.
 pose proof (renaming _ _ Datatypes.S HLeft) as PX;rewrite envshift_rename in PX.
 pose proof (renaming _ _ Datatypes.S HY) as PY;rewrite envshift_rename in PY.
 eapply ex_elim;[exact (ArithmeticEnvironmentAppendTotality.append_total G P l Q n k J HM HE HJ)|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;[eapply and_right;apply here|].
 eapply ArithmeticEnvironmentAppendShift.through_shifts;[relax PM|relax PC|relax PF|relax PX|relax PY|].
 eapply and_left;eapply and_right;eapply and_right;apply here.
Defined.
Definition totality_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=EnvironmentAppendParameters (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) in Imp (conditions P) (All (ArithmeticEnvironmentAppendSyntax.property P (Var 1) (Var 0)))))))))))))))))).
Proof. do 14 apply all_intro;apply imp_intro,ArithmeticEnvironmentAppendTotality.all_total,here. Defined.
Definition shift_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (let P:=EnvironmentAppendParameters (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (Imp (cover P) (All (ArithmeticEnvironmentAppendShiftSyntax.property P)))))))))))))))).
Proof. do 12 apply all_intro;apply imp_intro,imp_intro;apply ArithmeticEnvironmentAppendShift.all_coherent;[apply under,here|apply here]. Defined.
End ArithmeticEnvironmentAppendBridge.
Print Assumptions ArithmeticEnvironmentAppendBridge.construct_shifted.
Print Assumptions ArithmeticEnvironmentAppendBridge.totality_universal.
Print Assumptions ArithmeticEnvironmentAppendBridge.shift_universal.
