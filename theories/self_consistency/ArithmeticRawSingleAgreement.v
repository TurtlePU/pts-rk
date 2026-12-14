(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSyntax ArithmeticRawSingleLeaves ArithmeticRawSingleNodes ArithmeticRawReplacementFunctionLeaves ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments ArithmeticSubstitutionBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSteps.
Module ArithmeticRawSingleAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Import ArithmeticRawSingleSyntax.ArithmeticRawSingleSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition point_step G P t n k I E u v x
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) : derives G (Eq x v).
Proof.
 eapply checker;[|exact (input_model G P HM)|eapply and_left;exact HD|eapply and_right;exact HD].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application] G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [k;u;t;v]) (Eq x v)).
 split;[exact (ArithmeticRawSingleSteps.sort_step G P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.below_step G P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.selected_step G P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.above_step G P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.node_step G PiNode P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.node_step G LamNode P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|].
 split;[exact (ArithmeticRawSingleSteps.node_step G AppNode P t n k I E u v x HM HP HK HI HC HE HG HS HD HR)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 7 (env_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (env_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 8 apply imp_intro.
 eapply point_step;[relax PM|relax PP|
 apply under,under,under,under,under,under,under,here|
 apply under,under,under,under,under,under,here|
 apply under,under,under,under,under,here|
 apply under,under,under,under,here|
 apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_agreement G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition agreement G P t n k I E u v x
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) : derives G (Eq x v).
Proof.
 pose proof (all_elim G _ t (all_agreement G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P t n k I E u v x HM HP HK HI HC HE HG HS HD HR).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 17 (let P:=RawSingleParameters (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (All (property P))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 17 apply all_intro;apply imp_intro;apply all_agreement;apply here. Defined.
End ArithmeticRawSingleAgreement.
Print Assumptions ArithmeticRawSingleAgreement.agreement.
Print Assumptions ArithmeticRawSingleAgreement.universal.
