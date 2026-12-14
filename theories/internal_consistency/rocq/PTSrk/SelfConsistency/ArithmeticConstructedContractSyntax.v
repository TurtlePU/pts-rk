(** Bounded public beta-contraction output: five actual output models, the exact body node count and a Standard path bounded by one plus nodes(body) times the source count. All other auxiliary witnesses are hidden. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticModelTelescope ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds ArithmeticStandardExtensionBudget ArithmeticStandardBoundedPrefix ArithmeticTermNodesProgram ArithmeticFiniteSetActions ArithmeticWitnessAssignments.
Module ArithmeticConstructedContractSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds.
Definition storage B:=Add (ArithmeticFiniteSetActions.capacity (Succ (final_common B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (final_normal B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (final_path B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (final_standard B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (nodes B))) (nodes B))))).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?final_common_rename,?final_normal_rename,?final_path_rename,?final_standard_rename,?nodes_rename);reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?final_common_subst,?final_normal_subst,?final_path_subst,?final_standard_subst,?nodes_subst);reflexivity. Qed.
Definition bound_0 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (final_common B))) (storage B)).
Proof. unfold storage;do 0 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition bound_1 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (final_normal B))) (storage B)).
Proof. unfold storage;do 1 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition bound_2 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (final_path B))) (storage B)).
Proof. unfold storage;do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition bound_3 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (final_standard B))) (storage B)).
Proof. unfold storage;do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition bound_4 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (nodes B))) (storage B)).
Proof. unfold storage;do 4 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition bound_5 G B : derives G (Le (nodes B) (storage B)).
Proof. unfold storage;do 5 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive. Defined.
Definition point B n t j c b R N H S T z:=And (certificate (Original (final_common B)) R) (And (certificate (Normalized (final_normal B) R (final_common B)) N) (And (certificate (Head (final_path B) N (final_normal B)) H) (And (certificate (Standard (final_standard B) H (final_path B)) S) (And (certificate (Nodes (nodes B)) T) (And (ArithmeticTermNodesProgram.fact (nodes B) T c z) (ArithmeticStandardBoundedPrefix.result (final_standard B) S n t b (ArithmeticStandardExtensionBudget.one_step z j))))))).
Lemma point_rename B n t j c b R N H S T z f : rename_formula f (point B n t j c b R N H S T z)=point (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f c) (rename_term f b) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f T) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite !certificate_rename,ArithmeticTermNodesProgram.fact_rename,ArithmeticStandardBoundedPrefix.result_rename;cbn [map_request rename_term];rewrite !final_common_rename,!final_normal_rename,!final_path_rename,!final_standard_rename,!nodes_rename;reflexivity. Qed.
Lemma point_subst B n t j c b R N H S T z f : subst_formula f (point B n t j c b R N H S T z)=point (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f c) (subst_term f b) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f T) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite !certificate_subst,ArithmeticTermNodesProgram.fact_subst,ArithmeticStandardBoundedPrefix.result_subst;cbn [map_request subst_term];rewrite !final_common_subst,!final_normal_subst,!final_path_subst,!final_standard_subst,!nodes_subst;reflexivity. Qed.
Lemma point_bounded B n t j c b R N H S T z : bounded (point B n t j c b R N H S T z).
Proof. unfold point;apply bounded_and;[apply certificate_bounded|];apply bounded_and;[apply certificate_bounded|];apply bounded_and;[apply certificate_bounded|];apply bounded_and;[apply certificate_bounded|];apply bounded_and;[apply certificate_bounded|];apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|];apply ArithmeticStandardBoundedPrefix.result_bounded. Qed.
Definition package B n t j c b:=exists_block 6 (storage B) (point (up 6 B) (up 6 n) (up 6 t) (up 6 j) (up 6 c) (up 6 b) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B n t j c b f : rename_formula f (package B n t j c b)=package (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f c) (rename_term f b).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_subst B n t j c b f : subst_formula f (package B n t j c b)=package (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f c) (subst_term f b).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_bounded B n t j c b : bounded (package B n t j c b).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G B n t j c b R N H S T z
 (H0:derives G (Le R (ArithmeticFiniteSetActions.capacity (Succ (final_common B)))))
 (H1:derives G (Le N (ArithmeticFiniteSetActions.capacity (Succ (final_normal B)))))
 (H2:derives G (Le H (ArithmeticFiniteSetActions.capacity (Succ (final_path B)))))
 (H3:derives G (Le S (ArithmeticFiniteSetActions.capacity (Succ (final_standard B)))))
 (H4:derives G (Le T (ArithmeticFiniteSetActions.capacity (Succ (nodes B)))))
 (H5:derives G (Le z (nodes B)))
 (HP:derives G (point B n t j c b R N H S T z)) : derives G (package B n t j c b).
Proof. unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun i=>match i with 5=>R|4=>N|3=>H|2=>S|1=>T|_=>z end)).
 - intros [|[|[|[|[|[|k]]]]]] HK;try lia;cbn.
   + eapply transitive;[exact H5|apply bound_5].
   + eapply transitive;[exact H4|apply bound_4].
   + eapply transitive;[exact H3|apply bound_3].
   + eapply transitive;[exact H2|apply bound_2].
   + eapply transitive;[exact H1|apply bound_1].
   + eapply transitive;[exact H0|apply bound_0].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticConstructedContractSyntax.
