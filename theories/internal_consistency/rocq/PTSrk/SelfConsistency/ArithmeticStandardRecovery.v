(** One bounded target-code induction carries original Scope/code bounds and fixed-model Standard recovery. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoverySyntax ArithmeticNormalNodeEnvelope ArithmeticSubstitutionCodeSetup ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHeadPathHistorySyntax ArithmeticStandardBounds ArithmeticTreeCodes.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryConditions ArithmeticTermNodesPositive ArithmeticOffsetHeadEnvelope ArithmeticOffsetHistoryEnvelope ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticAffineIterationEnvelope ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors ArithmeticHeadBranchCounts ArithmeticStandardCodeEnvelope ArithmeticScopeConstructors ArithmeticStandardConstructors ArithmeticAdditionAssociativity ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryChildren StructuralCodes.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryValues ArithmeticStandardZero ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoverySteps.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions.
Module ArithmeticStandardRecovery.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStandardRecoverySyntax.ArithmeticStandardRecoverySyntax.
Import ArithmeticStandardRecoveryConditions.ArithmeticStandardRecoveryConditions.
Import ArithmeticStandardRecoveryBudget.ArithmeticStandardRecoveryBudget ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import StructuralCodes ArithmeticStandardRecoveryChildren.ArithmeticStandardRecoveryChildren.
Import ArithmeticStandardRecoveryValues.ArithmeticStandardRecoveryValues ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticStandardRecoverySteps.ArithmeticStandardRecoverySteps.
Definition point_step G f u n t j a p q (HC:derives G (conditions f))
 (IH:derives G (before (property f) u))
 (HF:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n t j u))
 (HS:derives G (state f n t j a p q)) : derives G (output f u n t j a q).
Proof.
 eapply ArithmeticStandardProgram.cases;[|exact (standard_model G f HC)|exact HF].
 split;[exact (leaf_branch G false f u n t j a p q HC HS)|].
 split;[exact (leaf_branch G true f u n t j a p q HC HS)|].
 split;[exact (node_branch G PiNode f u n t j a p q HC HS IH)|].
 split;[exact (node_branch G LamNode f u n t j a p q HC HS IH)|].
 split;[exact (node_branch G AppNode f u n t j a p q HC HS IH)|exact tt].
Defined.
Definition at_step G f u (HC:derives G (conditions f)) (IH:derives G (before (property f) u)) : derives G (at_code f u).
Proof.
 pose proof (push 6 (domain f) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 6 (domain f) G _ IH) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (point_step _ (fun z=>up 6 (f z)));[relax PC|relax PI|apply under,here|apply here].
Defined.
Definition all_recovered G f (HC:derives G (conditions f)) : derives G (All (property f)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro.
 eapply (at_step _ (fun z=>shift_term (f z)));[apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property f)) end;apply here.
Defined.
Definition recover G f u n t j a p q (HC:derives G (conditions f))
 (HF:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n t j u))
 (HS:derives G (state f n t j a p q)) : derives G (output f u n t j a q).
Proof. pose proof (all_elim G _ u (all_recovered G f HC)) as HA;rewrite property_inst in HA.
 exact (use_at G f u n t j a p q HA HF HS). Defined.
Definition inputs (f:nat->term):=And (conditions f)
 (And (ArithmeticStandardProgram.fact (f 10) (f 11) (f 25) (f 26) (f 27) (f 24))
 (state f (f 25) (f 26) (f 27) (f 28) (f 29) (f 30))).
Definition conclusion (f:nat->term):=output f (f 24) (f 25) (f 26) (f 27) (f 28) (f 30).
Definition construct G f (HI:derives G (inputs f)) : derives G (conclusion f).
Proof. eapply (recover G f (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|do 2 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 31 (Imp (inputs (fun z=>Var (30-z))) (conclusion (fun z=>Var (30-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 31 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticStandardRecovery.
Print Assumptions ArithmeticStandardRecovery.closed.
Print Assumptions ArithmeticStandardRecovery.recover.
