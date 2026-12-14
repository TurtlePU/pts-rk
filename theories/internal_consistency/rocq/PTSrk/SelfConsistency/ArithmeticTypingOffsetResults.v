From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticTypingOffsetLeaves ArithmeticAdditionOrder.
Module ArithmeticTypingOffsetResults.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetHeads.ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations
 ArithmeticTypingOffsetTransport.ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax
 ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.

Definition result P n E u B:=And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [n;E])
  (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [n;E;u;B]).
Lemma result_rename P n E u B f : rename_formula f (result P n E u B)=
  result (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f B).
Proof. unfold result;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition values G P n E u B v C (HU:derives G (Eq u v)) (HB:derives G (Eq B C))
  (HR:derives G (result P n E v C)) : derives G (result P n E u B).
Proof. apply and_intro;[eapply and_left;exact HR|eapply ArithmeticTypingOffsetLeaves.values_transport;[exact HU|exact HB|eapply and_right;exact HR]]. Defined.
Definition bound G P n E u B v C (HU:derives G (Eq u v)) (HB:derives G (Eq B C))
  (HW:derives G (Le (query Typing [n;E;u;B]) (out_aux_bound P))) :
  derives G (Le (query Typing [n;E;v;C]) (out_aux_bound P)).
Proof. exact (ArithmeticTypingOffsetLeaves.values_bound G _ n E u B v C HU HB HW). Defined.
Ltac push_fact count carrier H name :=
  pose proof (push count carrier _ _ H) as name;
  unfold raise in name;rewrite fact_rename in name;cbn [map rename_term] in name;
  repeat rewrite ?binary_rename,?unary_rename in name.
Ltac push_conditions count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite conditions_rename in name.
Ltac push_candidate count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite candidate_rename in name.
Ltac push_insertion count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;rewrite ArithmeticOffsetContextData.insertion_rename in name.
Ltac push_bound count carrier H name :=
  pose proof (push count carrier _ _ H) as name;unfold raise in name;cbn [rename_formula] in name;
  unfold query in name;rewrite invoke_rename in name;cbn [map rename_term] in name;
  repeat rewrite ?binary_rename,?unary_rename in name.
Definition depth_equal G P n m E u B (HE:derives G (Eq n m))
 (HR:derives G (result P n E u B)) : derives G (result P m E u B).
Proof. apply and_intro.
 - eapply transport;[|eapply and_left;exact HR]. split;[exact HE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|eapply and_right;exact HR]. split;[exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition next_result G P n E u B (HR:derives G (result P (Add (Succ n) (amount P)) E u B)) :
 derives G (result P (Succ (Add n (amount P))) E u B).
Proof. exact (depth_equal G P _ _ E u B (left_successor G n (amount P)) HR). Defined.
Definition next_normal G P n t
 (HN:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Normal) [Add (Succ n) (amount P);t])) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Normal) [Succ (Add n (amount P));t]).
Proof. eapply transport;[|exact HN]. split;[apply left_successor|split;[apply eq_reflexivity|exact tt]]. Defined.
End ArithmeticTypingOffsetResults.
Print Assumptions ArithmeticTypingOffsetResults.values.
Print Assumptions ArithmeticTypingOffsetResults.bound.
