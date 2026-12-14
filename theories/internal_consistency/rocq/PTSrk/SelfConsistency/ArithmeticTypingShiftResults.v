(** Joint target results and their equality/renaming laws. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticTypingShiftLeaves.
Module ArithmeticTypingShiftResults.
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
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition result P n E u B:=And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [n;E])
  (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [n;E;u;B]).
Lemma result_rename P n E u B f : rename_formula f (result P n E u B)=
  result (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f B).
Proof. unfold result;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition values G P n E u B v C (HU:derives G (Eq u v)) (HB:derives G (Eq B C))
  (HR:derives G (result P n E v C)) : derives G (result P n E u B).
Proof. apply and_intro;[eapply and_left;exact HR|eapply ArithmeticTypingShiftLeaves.values_transport;[exact HU|exact HB|eapply and_right;exact HR]]. Defined.
Definition bound G P n E u B v C (HU:derives G (Eq u v)) (HB:derives G (Eq B C))
  (HW:derives G (Le (query Typing [n;E;u;B]) (out_aux_bound P))) :
  derives G (Le (query Typing [n;E;v;C]) (out_aux_bound P)).
Proof. exact (ArithmeticTypingShiftLeaves.values_bound G _ n E u B v C HU HB HW). Defined.
Ltac push_fact count carrier H name :=
  pose proof (push count carrier _ _ H) as name;
  unfold raise in name;rewrite fact_rename in name;cbn [map rename_term] in name;
  repeat rewrite ?binary_rename,?unary_rename in name.
Ltac push_conditions count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite conditions_rename in name.
Ltac push_candidate count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite candidate_rename in name.
Ltac push_insertion count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite ArithmeticContextInsertionSyntax.insertion_rename in name.
Ltac push_bound count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;cbn [rename_formula] in name;
  unfold query in name;rewrite invoke_rename in name;cbn [map rename_term] in name;
  repeat rewrite ?binary_rename,?unary_rename in name.
End ArithmeticTypingShiftResults.
Print Assumptions ArithmeticTypingShiftResults.values.
Print Assumptions ArithmeticTypingShiftResults.bound.
