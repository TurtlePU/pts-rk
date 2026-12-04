(** An affine code envelope for every literal original reduction step, derived
    in EA by bounded induction. No successful output envelope is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeBeta ArithmeticOriginalStepCodeNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSteps.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram.
Module ArithmeticOriginalStepCodeEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticOriginalStepCodeSteps.ArithmeticOriginalStepCodeSteps.
Definition point_step G W R V T N H K S C t n  u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (HI:derives G (inputs W R V T N H K S C t n  u s e)) : derives G (result K S e s u).
Proof.
 eapply ArithmeticOriginalStepProgram.cases;[|exact (step_model G W R V T N H K S C HM)|exact (data_step G W R V T N H K S C t n u s e HI)].
 split;[eapply beta_branch;[exact HM|exact HI]|].
 split;[eapply left_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply right_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply left_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply right_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply left_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply right_branch;[exact HM|exact HP|exact HI]|exact tt].
Defined.
Definition at_step G W R V T N H K S C t
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t)) : derives G (at_code W R V T N H K S C t).
Proof.
 pose proof (push 4 (range V N C) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 4 (range V N C) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_bounded G W R V T N H K S C
 (HM:derives G (models W R V T N H K S C)) : derives G (All (property W R V T N H K S C)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?D _=>refine (eq_rect _ (fun A=>derives D A) _ _ (past_property W R V T N H K S C)) end;apply here.
Defined.
Definition bounded G W R V T N H K S C t n  u s e
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C t n  u s e)) : derives G (result K S e s u).
Proof.
 pose proof (all_elim G _ t (all_bounded G W R V T N H K S C HM)) as D;rewrite property_inst in D.
 exact (use_at G W R V T N H K S C t n  u s e D HI).
Defined.
Definition bound G W R V T N H K S C t n  u s e
 (HM:derives G (models W R V T N H K S C))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t s))
 (HS:derives G (fact R (Succ W) Scope [n;t]))
 (HF:derives G (step V T n t  u))
 (HK:derives G (Le (Add n s) K)) (HB:derives G (Le s S))
 (HC:derives G (Le (budget K S e s) C))
 (HE:derives G (envelope e t)) : derives G (result K S e s u).
Proof.
 eapply bounded;[exact HM|].
 apply and_intro;[exact HT|]. apply and_intro;[exact HS|].
 apply and_intro;[exact HF|]. apply and_intro;[exact HK|].
 apply and_intro;[exact HB|]. apply and_intro;[exact HC|exact HE].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp (models (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (All (property (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 9 apply all_intro;apply imp_intro,all_bounded,here. Defined.
End ArithmeticOriginalStepCodeEnvelope.
Print Assumptions ArithmeticOriginalStepCodeEnvelope.bound.
Print Assumptions ArithmeticOriginalStepCodeEnvelope.universal.
