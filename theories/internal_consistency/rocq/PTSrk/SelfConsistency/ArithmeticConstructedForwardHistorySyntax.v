(** A bounded seven-witness output for supplied-tower forward iteration: genuine common and step models, source scope, normal endpoint, length and an actual reverse digit history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticFiniteSetActions ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticWitnessAssignments.
Module ArithmeticConstructedForwardHistorySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition storage M:=Add (ArithmeticFiniteSetActions.capacity (Succ M)) (ArithmeticNormalHistorySyntax.storage M).
Lemma storage_rename M f : rename_term f (storage M)=storage (rename_term f M).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Lemma storage_subst M f : subst_term f (storage M)=storage (subst_term f M).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Definition point M n u c i R N H S Q l L:=And (ArithmeticStandardChainSyntax.common M R N H S) (And (ArithmeticNormalStepProgram.model M N (Succ M) Q) (And (fact R (Succ M) Scope [n;u]) (And (ArithmeticNormalizedFacts.fact N (Succ M) ArithmeticNormalizedProgram.Normal [n;c]) (ArithmeticNormalHistorySyntax.point M Q n u c i l L)))).
Lemma point_rename M n u c i R N H S Q l L f : rename_formula f (point M n u c i R N H S Q l L)=point (rename_term f M) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f i) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f Q) (rename_term f l) (rename_term f L).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [rename_formula];rewrite ArithmeticStandardChainSyntax.common_rename,ArithmeticNormalStepProgram.model_rename,!fact_rename,ArithmeticNormalHistorySyntax.point_rename;reflexivity. Qed.
Lemma point_subst M n u c i R N H S Q l L f : subst_formula f (point M n u c i R N H S Q l L)=point (subst_term f M) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f i) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f Q) (subst_term f l) (subst_term f L).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticStandardChainSyntax.common_subst,ArithmeticNormalStepProgram.model_subst,!fact_subst,ArithmeticNormalHistorySyntax.point_subst;reflexivity. Qed.
Lemma point_bounded M n u c i R N H S Q l L : bounded (point M n u c i R N H S Q l L).
Proof. unfold point;apply bounded_and;[apply ArithmeticStandardChainSyntax.common_bounded|];apply bounded_and;[apply ArithmeticNormalStepProgram.model_bounded|];apply bounded_and;[apply fact_bounded|];apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|apply ArithmeticNormalHistorySyntax.point_bounded]. Qed.
Definition package M n u c i:=exists_block 7 (storage M) (point (up 7 M) (up 7 n) (up 7 u) (up 7 c) (up 7 i) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename M n u c i f : rename_formula f (package M n u c i)=package (rename_term f M) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f i).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_subst M n u c i f : subst_formula f (package M n u c i)=package (subst_term f M) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f i).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_bounded M n u c i : bounded (package M n u c i).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G M n u c i R N H S Q l L
 (BR:derives G (Le R (storage M)))
 (BN:derives G (Le N (storage M)))
 (BH:derives G (Le H (storage M)))
 (BS:derives G (Le S (storage M)))
 (BQ:derives G (Le Q (storage M)))
 (HP:derives G (point M n u c i R N H S Q l L)) : derives G (package M n u c i).
Proof.
 assert (HH:derives G (ArithmeticNormalHistorySyntax.history M Q n u c l L)) by (do 5 eapply and_right;exact HP).
 assert (BL:derives G (Le L (storage M))) by (eapply transitive;[exact (ArithmeticNormalHistoryConstructors.table_storage G M Q n u c l L HH)|apply extend_left]).
 assert (Bl:derives G (Le l (storage M))) by (eapply transitive;[apply ArithmeticNormalHistoryConstructors.length_storage;exact (ArithmeticNormalHistorySyntax.length_bound G M Q n u c l L HH)|apply extend_left]).
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 7 _ _ (fun k=>match k with 0=>L|1=>l|2=>Q|3=>S|4=>H|5=>N|_=>R end)).
 - intros [|[|[|[|[|[|[|k]]]]]]] HK;try lia;assumption.
 - rewrite point_subst,!assign_up;exact HP.
Defined.

End ArithmeticConstructedForwardHistorySyntax.
