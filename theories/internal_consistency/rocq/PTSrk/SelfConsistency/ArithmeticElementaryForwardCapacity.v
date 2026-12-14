(** Uniform fixed-height capacity for constructed forward readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInitial ArithmeticFixedForwardIteration ArithmeticFixedForwardInvariant ArithmeticFixedHistoryBudget ArithmeticFixedHistorySyntax ArithmeticFixedHistoryReadback ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticFixedForwardSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForward ArithmeticWitnessAssignments.
Module ArithmeticElementaryForwardCapacity.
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
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseAssignments.ArithmeticClauseAssignments.

Import ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels.ArithmeticElementaryForwardModels.

Definition limit A:=ArithmeticTermTowerBounds.iterate ArithmeticElementaryForwardSyntax.fixed_height A.
Lemma limit_rename A rho : rename_term rho (limit A)=limit (rename_term rho A).
Proof. unfold limit;apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Definition fields (f:nat->term) A:=And (Le (f 5) A) (And (Le (f 6) A)
 (And (Le (f 7) A) (And (Le (f 8) A) (And (Le (f 9) A) (Le (f 10) A))))).
Definition capacity G f A (HB:derives G (fields f A)) : derives G (Le (bound f) (limit A)).
Proof.
 change (derives G (Le (ArithmeticElementaryForwardSyntax.limit (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)) (limit A))).
 eapply ArithmeticElementaryForwardSyntax.tower_bound;
 [eapply and_left;exact HB|eapply and_left;eapply and_right;exact HB|
 eapply and_left;do 2 eapply and_right;exact HB|eapply and_left;do 3 eapply and_right;exact HB|
 eapply and_left;do 4 eapply and_right;exact HB|do 5 eapply and_right;exact HB].
Defined.
Definition result_at (f:nat->term) A:=exists_block 1 A
 (ArithmeticNormalizedFacts.fact (up 1 (f 14)) (Succ (up 1 (f 13))) ArithmeticNormalizedProgram.ReadN [up 1 (f 5);up 1 (f 10);Var 0;up 1 (f 8)]).
Lemma result_at_rename f A rho : rename_formula rho (result_at f A)=result_at (fun z=>rename_term rho (f z)) (rename_term rho A).
Proof. unfold result_at;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticNormalizedFacts.fact_rename;cbn [rename_term map];rewrite !up_rename;reflexivity. Qed.
Definition introduce G f A d (HD:derives G (Le d A))
 (HF:derives G (ArithmeticNormalizedFacts.fact (f 14) (Succ (f 13)) ArithmeticNormalizedProgram.ReadN [f 5;f 10;d;f 8])) : derives G (result_at f A).
Proof. unfold result_at;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>d));
 [intros z Hz;exact HD|unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term map];rewrite !assign_up;exact HF]. Defined.
Definition enlarge G f A (HA:derives G (Le (bound f) A))
 (HR:derives G (result f)) : derives G (result_at f A).
Proof.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula] in PA.
 unfold result in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_at_rename.
 eapply (introduce _ (fun z=>shift_term (f z)) (shift_term A) (Var 0)).
 - eapply transitive;[eapply and_left;apply here|relax PA].
 - eapply and_right;apply here.
Defined.
Definition construct G f A (HI:derives G (inputs f)) (HB:derives G (fields f A))
 (MR:derives G (model (f 11) (f 12) (Succ (f 11))))
 (MN:derives G (ArithmeticNormalizedFacts.model (f 13) (f 12) (Succ (f 11)) (f 14) (Succ (f 13))))
 (BW:derives G (Le (limit A) (f 11))) (BZ:derives G (Le (limit A) (f 13))) : derives G (result_at f (limit A)).
Proof.
 pose proof (capacity G f A HB) as BC.
 apply enlarge;[exact BC|apply ArithmeticElementaryForward.construct;[exact HI|]].
 unfold destination;apply and_intro;[exact MR|apply and_intro;[exact MN|]].
 apply and_intro;eapply transitive;[exact BC|exact BW|exact BC|exact BZ].
Defined.
End ArithmeticElementaryForwardCapacity.
Print Assumptions ArithmeticElementaryForwardCapacity.construct.
