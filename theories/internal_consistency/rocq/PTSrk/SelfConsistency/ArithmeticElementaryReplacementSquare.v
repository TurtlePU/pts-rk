(** Eliminate all three actual raw replacement/readback packages. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackSupportSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticRawReplacementProgram
 ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments ArithmeticOrderDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawInterchange
 ArithmeticUniformSubstitutionReadback ArithmeticRawReadbackPackage ArithmeticRawInterchangeSyntax
 ArithmeticOriginalModelExistence ArithmeticHereditaryFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryCarrier ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentCarrier
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticReadbackForwardAdapter ArithmeticForwardTransitionBounds ArithmeticForwardReservoir
 ArithmeticFixedTowerReserve ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticReadbackCommonChain.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementarySubstitutionReadback ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementaryForwardCapacity.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReplacementSquareSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReplacementSquareModels.
Module ArithmeticElementaryReplacementSquare.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Import ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Import ArithmeticElementaryReplacementSquareSyntax.ArithmeticElementaryReplacementSquareSyntax ArithmeticElementaryReplacementSquareModels.ArithmeticElementaryReplacementSquareModels.
Definition after_argument G f b a (HI:derives G (data f))
 (HB:derives G (body_point f b)) (HA:derives G (argument_point f a))
 (HC:derives G (contractum_package f)) : derives G (output f).
Proof.
 pose proof (push 5 (f 23) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 23) G _ HB) as PB;unfold ArithmeticQuantifierBlocks.raise in PB;rewrite body_point_rename in PB.
 pose proof (push 5 (f 23) G _ HA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite argument_point_rename in PA.
 unfold contractum_package,ArithmeticRawReadbackPackage.package in HC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (from_points _ (fun i=>up 5 (f i))
 (join (fun i=>up 5 (b i)) (fun i=>up 5 (a i)) (fun i=>Var (4-i))));[relax PI|].
 apply and_intro;[relax PB|apply and_intro;[relax PA|apply here]].
Defined.
Definition after_body G f b (HI:derives G (data f))
 (HB:derives G (body_point f b)) (HA:derives G (argument_package f))
 (HC:derives G (contractum_package f)) : derives G (output f).
Proof.
 pose proof (push 5 (f 17) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 17) G _ HB) as PB;unfold ArithmeticQuantifierBlocks.raise in PB;rewrite body_point_rename in PB.
 pose proof (push 5 (f 17) G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;rewrite contractum_package_rename in PC.
 unfold argument_package,ArithmeticRawReadbackPackage.package in HA.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HA].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (after_argument _ (fun i=>up 5 (f i)) (fun i=>up 5 (b i)) (fun i=>Var (4-i)));
 [relax PI|relax PB|apply here|relax PC].
Defined.
Definition construct G f (HI:derives G (data f)) (HP:derives G (packages f)) : derives G (output f).
Proof.
 pose proof (and_left _ _ _ HP) as HB.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HA.
 pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HC.
 pose proof (push 5 (f 11) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 11) G _ HA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite argument_package_rename in PA.
 pose proof (push 5 (f 11) G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;rewrite contractum_package_rename in PC.
 unfold body_package,ArithmeticRawReadbackPackage.package in HB.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HB].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (after_body _ (fun i=>up 5 (f i)) (fun i=>Var (4-i)));
 [relax PI| |relax PA|relax PC].
 unfold body_point,up;cbn [rename_term];rewrite <-ArithmeticRawInterchangeSyntax.lifted_rename;apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 33
 (Imp (data (fun i=>Var (32-i))) (Imp (packages (fun i=>Var (32-i))) (output (fun i=>Var (32-i))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 33 apply all_intro;do 2 apply imp_intro;eapply construct;[apply under,here|apply here]. Defined.
End ArithmeticElementaryReplacementSquare.
Print Assumptions ArithmeticElementaryReplacementSquare.universal.
