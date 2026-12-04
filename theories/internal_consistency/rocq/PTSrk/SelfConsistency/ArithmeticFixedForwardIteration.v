(** Fixed helper models and bounded raw/code/work state for forward iteration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardSyntax ArithmeticFixedForwardModelLift ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInvariant ArithmeticCountedForwardTransitionSyntax ArithmeticForwardTransitionSyntax ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticForwardWorkEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardAdvance ArithmeticCountedForwardTransition ArithmeticNormalHistoryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticForwardTransitionBounds.
Module ArithmeticFixedForwardIteration.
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
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
Import ArithmeticFixedForwardSyntax.ArithmeticFixedForwardSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticFixedForwardInvariant.ArithmeticFixedForwardInvariant.
Definition positive G f i t u p j R1 N1 H1 S1 Q1 s v a d
 (HC:derives G (conditions f)) (IH:derives G (before (property f) i))
 (HS:derives G (state f i t u p j))
 (HT:derives G (ArithmeticCountedForwardTransitionSyntax.point (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) j u R1 N1 H1 S1 Q1 s v a d)) : derives G (result f i u).
Proof.
 pose proof (ArithmeticFixedForwardAdvance.advance G f i t u p j R1 N1 H1 S1 Q1 s v a d HC HS HT) as NEXT.
 pose proof (and_left _ _ _ NEXT) as NS.
 pose proof (and_left _ _ _ (and_right _ _ _ NEXT)) as HE.
 pose proof (prior G f i a s v (Succ p) d IH (smaller G i a HE) (assignment_bounds G f a s v (Succ p) d NS) NS) as HH.
 eapply ArithmeticNormalHistoryConstructors.prepend;
 [exact (remaining_step_bound G f i t u p j HS)|exact HE|do 2 eapply and_right;exact NEXT|exact HH].
Defined.
Definition with_package G f i t u p j (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i t u p j))
 (HT:derives G (ArithmeticCountedForwardTransitionSyntax.package (common (f 0) (f 1) (f 2)) (f 13) t i (f 14) j u)) : derives G (result f i u).
Proof.
 pose proof (push 9 (ArithmeticForwardTransitionBounds.storage (common (f 0) (f 1) (f 2))) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 9 (ArithmeticForwardTransitionBounds.storage (common (f 0) (f 1) (f 2))) G _ IH) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 pose proof (push 9 (ArithmeticForwardTransitionBounds.storage (common (f 0) (f 1) (f 2))) G _ HS) as PS;unfold raise in PS;rewrite state_rename in PS.
 unfold ArithmeticCountedForwardTransitionSyntax.package in HT;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HT];unfold raise;rewrite result_rename.
 eapply (positive _ (fun z=>up 9 (f z)) (up 9 i) (up 9 t) (up 9 u) (up 9 p) (up 9 j) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PC|apply under;exact PI|apply under;exact PS|].
 unfold up;rewrite <-common_rename;apply here.
Defined.
Definition point_step G f i t u p j (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i t u p j)) : derives G (result f i u).
Proof.
 pose proof (ArithmeticCountedForwardTransition.construct G (common (f 0) (f 1) (f 2)) (f 3) (f 4) (f 5) (f 6) (f 13) t i (f 14) j u (forward G f i t u p j HS)) as HT.
 eapply or_elim;[exact HT| |].
 - eapply ArithmeticNormalHistoryConstructors.stopped;[apply here|apply under;exact (endpoint_step_bound G f HC)].
 - eapply (with_package _ f i t u p j);[apply under;exact HC|apply under;exact IH|apply under;exact HS|apply here].
Defined.
Definition at_step G f i (HC:derives G (conditions f)) (IH:derives G (before (property f) i)) : derives G (at_code f i).
Proof.
 pose proof (push 4 (domain f) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 4 (domain f) G _ IH) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply (point_step _ (fun z=>up 4 (f z)));[apply under;exact PC|apply under;exact PI|apply here].
Defined.
Definition all_histories G f (HC:derives G (conditions f)) : derives G (All (property f)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro;eapply (at_step _ (fun z=>shift_term (f z)));[apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property f)) end;apply here.
Defined.
Definition run G f i t u p j (HC:derives G (conditions f)) (HS:derives G (state f i t u p j)) : derives G (result f i u).
Proof. pose proof (all_elim G _ i (all_histories G f HC)) as HA;rewrite property_inst in HA.
 exact (use_at G f i t u p j HA (assignment_bounds G f i t u p j HS) HS). Defined.
Definition inputs (f:nat->term):=And (conditions f) (state f (f 15) (f 16) (f 17) (f 18) (f 19)).
Definition conclusion (f:nat->term):=result f (f 15) (f 17).
Definition construct G f (HI:derives G (inputs f)) : derives G (conclusion f).
Proof. eapply (run G f (f 15) (f 16) (f 17) (f 18) (f 19));[eapply and_left;exact HI|eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 20 (Imp (inputs (fun z=>Var (19-z))) (conclusion (fun z=>Var (19-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 20 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticFixedForwardIteration.
Print Assumptions ArithmeticFixedForwardIteration.closed.
Print Assumptions ArithmeticFixedForwardIteration.run.
