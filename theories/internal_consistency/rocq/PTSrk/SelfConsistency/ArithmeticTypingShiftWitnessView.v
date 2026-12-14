(** Project a constructed Shift certificate to a witness bounded by its
    actual finite relation carrier. The guarded fact supplies that bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant
  ArithmeticAuxiliaryTypingConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticShiftOutputSyntax ArithmeticWitnessAssignments.
Module ArithmeticTypingShiftWitnessView.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads.ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations.ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport.ArithmeticTypingShiftTransport
  ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition view Z S k t:=exists_block 1 Z
  (fact (up 1 S) (Succ (up 1 Z)) Shift [up 1 k;up 1 t;Var 0]).
Lemma view_rename Z S k t f : rename_formula f (view Z S k t)=
  view (rename_term f Z) (rename_term f S) (rename_term f k) (rename_term f t).
Proof.
  unfold view;rewrite block_rename,fact_rename;cbn [map rename_term];rewrite !up_rename;reflexivity.
Qed.
Definition introduce G Z S k t u (HF:derives G (fact S (Succ Z) Shift [k;t;u])) :
  derives G (view Z S k t).
Proof.
  unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>u)).
  - intros i Hi;apply reflects;exact (field_bound G _ _ Shift [k;t;u] 2 HF).
  - rewrite fact_subst;cbn [map subst_term];rewrite !assign_up;exact HF.
Defined.
Definition project G Z S n k t (HF:derives G (ArithmeticShiftOutputSyntax.certificate Z S n k t)) :
  derives G (view Z S k t).
Proof.
  eapply ex_elim;[exact HF|];unfold shift_formula;rewrite view_rename.
  eapply introduce;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticTypingShiftWitnessView.
Print Assumptions ArithmeticTypingShiftWitnessView.project.
