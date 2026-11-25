(** Acyclic elementary carriers for the three lookup-completion models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticInterchangeCarrier ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticOffsetShiftProgram ArithmeticContextLookupTotalSyntax.
Module ArithmeticContextLookupModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticContextLookupTotalSyntax.ArithmeticContextLookupTotalSyntax.

Definition offset_limit B:=ArithmeticOffsetShiftEnvelopes.limit B.
Definition completion_limit B:=Add
 (Add (ArithmeticInterchangeCarrier.limit (offset_limit B)) (ArithmeticSerializationBounds.limit B))
 (invoke Lookup [B;B;offset_limit B]).
Definition storage B:=Add (capacity (Succ (offset_limit B))) (capacity (Succ (completion_limit B))).
Definition instance B S T U:=OffsetShiftCoherenceParameters (offset_limit B) (completion_limit B) S T U.
Lemma offset_limit_rename B f : rename_term f (offset_limit B)=offset_limit (rename_term f B).
Proof. apply ArithmeticOffsetShiftEnvelopes.limit_rename. Qed.
Lemma offset_limit_subst B f : subst_term f (offset_limit B)=offset_limit (subst_term f B).
Proof. apply ArithmeticOffsetShiftEnvelopes.limit_subst. Qed.
Lemma completion_limit_rename B f : rename_term f (completion_limit B)=completion_limit (rename_term f B).
Proof. unfold completion_limit,ArithmeticInterchangeCarrier.limit;cbn [rename_term];rewrite !invoke_rename;cbn [map];rewrite !offset_limit_rename,ArithmeticSerializationBounds.limit_rename;reflexivity. Qed.
Lemma completion_limit_subst B f : subst_term f (completion_limit B)=completion_limit (subst_term f B).
Proof. unfold completion_limit,ArithmeticInterchangeCarrier.limit;cbn [subst_term];rewrite !invoke_subst;cbn [map];rewrite !offset_limit_subst,ArithmeticSerializationBounds.limit_subst;reflexivity. Qed.
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,capacity;cbn [rename_term];rewrite offset_limit_rename,completion_limit_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,capacity;cbn [subst_term];rewrite offset_limit_subst,completion_limit_subst;reflexivity. Qed.
Lemma instance_rename B S T U f : rename_parameters f (instance B S T U)=
 instance (rename_term f B) (rename_term f S) (rename_term f T) (rename_term f U).
Proof. unfold instance,rename_parameters,map_parameters;cbn [offset_bound completion_bound syntax_table offset_table completion_table];rewrite offset_limit_rename,completion_limit_rename;reflexivity. Qed.
Definition point B S T U:=And (model (offset_limit B) S (Succ (offset_limit B)))
 (And (ArithmeticOffsetShiftProgram.model (offset_limit B) S (Succ (offset_limit B)) T (Succ (offset_limit B)))
 (model (completion_limit B) U (Succ (completion_limit B)))).
Definition package B:=exists_block 3 (storage B) (point (up 3 B) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded B S T U : bounded (point B S T U).
Proof. unfold point;apply bounded_and;[apply original_model_bounded|apply bounded_and;[apply ArithmeticOffsetShiftProgram.model_bounded|apply original_model_bounded]]. Qed.
Lemma package_bounded B : bounded (package B).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B S T U f : rename_formula f (point B S T U)=point (rename_term f B) (rename_term f S) (rename_term f T) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite !model_rename,ArithmeticOffsetShiftProgram.model_rename;cbn [rename_term];rewrite !offset_limit_rename,!completion_limit_rename;reflexivity. Qed.
Lemma package_rename B f : rename_formula f (package B)=package (rename_term f B).
Proof. unfold package;rewrite block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B S T U f : subst_formula f (point B S T U)=point (subst_term f B) (subst_term f S) (subst_term f T) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite !original_model_subst,ArithmeticOffsetShiftProgram.model_subst;cbn [subst_term];rewrite !offset_limit_subst,!completion_limit_subst;reflexivity. Qed.
Lemma package_subst B f : subst_formula f (package B)=package (subst_term f B).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B S T U
 (BS:derives G (Le S (capacity (Succ (offset_limit B)))))
 (BT:derives G (Le T (capacity (Succ (offset_limit B)))))
 (BU:derives G (Le U (capacity (Succ (completion_limit B)))))
 (HM:derives G (point B S T U)) : derives G (package B).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>U|1=>T|_=>S end)).
 - intros [|[|[|z]]] Hz;try lia;unfold storage;eapply transitive;
   [exact BU|apply ArithmeticDigitBounds.extend_left|exact BT|apply extend_right|exact BS|apply extend_right].
 - rewrite point_subst;cbn [subst_term];rewrite assign_up;exact HM.
Defined.
Definition ready G B S T U (HM:derives G (point B S T U)) : derives G (conditions (instance B S T U)).
Proof.
 unfold conditions,instance;cbn [offset_bound completion_bound syntax_table offset_table completion_table].
 apply and_intro;[eapply and_left;exact HM|apply and_intro;[eapply and_left;eapply and_right;exact HM|]].
 apply and_intro;[eapply and_right;eapply and_right;exact HM|].
 unfold completion_limit;eapply transitive;apply extend_right.
Defined.
Definition capacities G B S T U : derives G (covers (instance B S T U) B).
Proof.
 unfold covers,instance;cbn [offset_bound completion_bound].
 apply and_intro;[apply reflexive|apply and_intro];unfold completion_limit.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply extend_right].
 - apply ArithmeticDigitBounds.extend_left.
Defined.
End ArithmeticContextLookupModelSyntax.
Print Assumptions ArithmeticContextLookupModelSyntax.ready.
Print Assumptions ArithmeticContextLookupModelSyntax.capacities.
