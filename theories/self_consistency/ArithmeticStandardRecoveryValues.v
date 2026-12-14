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
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions.
Module ArithmeticStandardRecoveryValues.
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
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition transport_output G f u v n t j a q (EV:derives G (Eq u v))
 (HO:derives G (output f u n t j a q)) : derives G (output f v n t j a q).
Proof. apply and_intro.
 - eapply ArithmeticUniformNormalCodeStep.entry_transport;[exact EV|eapply and_left;exact HO].
 - eapply ArithmeticStandardBounds.transport;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact EV|eapply and_right;exact HO].
Defined.
Definition leaf_value G (variable:bool) f n t j a p q z (HC:derives G (conditions f))
 (HS:derives G (state f n t j a p q))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t j (unary (if variable then TVar else TSort) z))) :
 derives G (output f (unary (if variable then TVar else TSort) z) n t j a q).
Proof.
 pose proof (phase G f n t j a p q j _ HC HS (reflexive G j) HP) as PH.
 assert (HE:derives G (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) (clock f q j a) n (unary (if variable then TVar else TSort) z))).
 { apply and_intro;[eapply and_left;eapply and_right;exact PH|].
 eapply ArithmeticCallEnvelope.enlarge;
 [apply ArithmeticAffineIterationEnvelope.monotone;exact (head_time G f n t j a p q j HC HS (reflexive G j))|do 2 eapply and_right;exact PH]. }
 apply and_intro;[exact HE|].
 eapply (ArithmeticStandardConstructors.leaf_intro G (f 22) (f 21) (Succ (f 18)) (f 23) variable (if variable then 1 else 0) n t j z);
 [destruct variable;reflexivity|exact (destination_standard G f HC)| |].
 - exact (recover_head G f n t j a p q j _ HC HS (reflexive G j) HP).
 - eapply standard_query;[exact HC|exact HS|eapply and_right;exact HE].
Defined.
Definition node_with_counts G kind f u n t j a p q h i k x y c d r s
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q))
 (EJ:derives G (Eq (Add h (Add i k)) j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h (binary (tag kind) x y)))
 (PL:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n x i c))
 (PR:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) (next kind n) y k d))
 (IH:derives G (before (property f) u))
 (BL:derives G (Le (Succ c) u)) (BD:derives G (Le (Succ d) u))
 (BR:derives G (Le r (ArithmeticQuadraticEnvelope.value (f 14) (Add p h))))
 (BS:derives G (Le s (ArithmeticQuadraticEnvelope.value (f 14) (Add p h))))
 (CP:derives G (ArithmeticHeadBranchCounts.point (f 8) (f 9) (f 13) a j h i k x y r s)) :
 derives G (output f (binary (tag kind) c d) n t j a q).
Proof.
 pose proof (phase G f n t j a p q h _ HC HS (head_count G h i k j EJ) HP) as PH.
 pose proof (ArithmeticStandardCodeEnvelope.children G kind (f 0) (f 1) (context f) (f 13) (f 15) (Succ (Add q h)) n x y (original_model G f HC) (and_right _ _ _ PH)) as CE.
 assert (SL:derives G (state f n x i r (Add p h) (Succ (Add q h)))).
 { eapply child_state;
 [exact HS|exact (ArithmeticHeadBranchCounts.left_time G h i k j EJ)|apply successor_right,reflexive|eapply and_left;do 2 eapply and_right;exact CP|exact BR|eapply and_left;exact CP|eapply and_left;exact CE]. }
 assert (SR:derives G (state f (next kind n) y k s (Add p h) (Succ (Add q h)))).
 { eapply child_state;
 [exact HS|exact (ArithmeticHeadBranchCounts.right_time G h i k j EJ)|destruct kind;cbn [next];first [apply reflexive|apply successor_right,reflexive]|do 3 eapply and_right;exact CP|exact BS|eapply and_left;eapply and_right;exact CP|eapply and_right;exact CE]. }
 eapply join;[exact HC|exact HS|exact EJ|exact HP|eapply and_left;do 2 eapply and_right;exact CP|do 3 eapply and_right;exact CP| |].
 - exact (prior G f u c n x i r (Add p h) (Succ (Add q h)) IH BL PL SL).
 - exact (prior G f u d (next kind n) y k s (Add p h) (Succ (Add q h)) IH BD PR SR).
Defined.
Definition node_value G kind f u n t j a p q h i k x y c d
 (HC:derives G (conditions f)) (HS:derives G (state f n t j a p q))
 (EJ:derives G (Eq (Add h (Add i k)) j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) n t h (binary (tag kind) x y)))
 (PL:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n x i c))
 (PR:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) (next kind n) y k d))
 (IH:derives G (before (property f) u))
 (BL:derives G (Le (Succ c) u)) (BD:derives G (Le (Succ d) u)) :
 derives G (output f (binary (tag kind) c d) n t j a q).
Proof.
 pose (E:=ArithmeticQuadraticEnvelope.value (f 14) (Add p h)).
 pose proof (push 2 E G _ HC) as PHC;unfold raise in PHC;rewrite conditions_rename in PHC.
 pose proof (push 2 E G _ HS) as PHS;unfold raise in PHS;rewrite state_rename in PHS.
 pose proof (push 2 E G _ EJ) as PEJ;unfold raise in PEJ;cbn [rename_formula rename_term] in PEJ.
 pose proof (push 2 E G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP.
 pose proof (push 2 E G _ PL) as PPL;unfold raise in PPL;rewrite ArithmeticStandardProgram.fact_rename in PPL.
 pose proof (push 2 E G _ PR) as PPR;unfold raise in PPR;rewrite ArithmeticStandardProgram.fact_rename,next_rename in PPR.
 pose proof (push 2 E G _ IH) as PIH;unfold raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 2 E G _ BL) as PBL;unfold raise in PBL;cbn [rename_formula rename_term] in PBL.
 pose proof (push 2 E G _ BD) as PBD;unfold raise in PBD;cbn [rename_formula rename_term] in PBD.
 pose proof (counts G kind f n t j a p q h i k x y HC HS EJ HP) as CW.
 unfold ArithmeticHeadBranchCounts.children in CW.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact CW].
 unfold raise;rewrite output_rename,binary_rename.
 eapply (node_with_counts _ kind (fun z=>up 2 (f z)) (up 2 u) (up 2 n) (up 2 t) (up 2 j) (up 2 a) (up 2 p) (up 2 q) (up 2 h) (up 2 i) (up 2 k) (up 2 x) (up 2 y) (up 2 c) (up 2 d) (Var 1) (Var 0));
 [relax PHC|relax PHS|relax PEJ|relax PHP|relax PPL|relax PPR|relax PIH|relax PBL|relax PBD| | |apply here].
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 E G 1 ltac:(lia)).
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 E G 0 ltac:(lia)).
Defined.
End ArithmeticStandardRecoveryValues.
Print Assumptions ArithmeticStandardRecoveryValues.leaf_value.
Print Assumptions ArithmeticStandardRecoveryValues.node_value.
