(** The actual raw binder map preserves the existing iterated representation and scope: identify it with the constructed next map by proved functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalOperations ArithmeticRawEnvironmentLaws ArithmeticIteratedEnvironmentNext ArithmeticIteratedEnvironmentZero ArithmeticIteratedEnvironmentSyntax.
Module ArithmeticRawIteratedEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax.
Definition lifted F:=binary GExtend F (unary TVar Zero).
Lemma lifted_rename F rho : rename_term rho (lifted F)=lifted (rename_term rho F).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Definition linked P d n k E F:=And (represented P (Succ d) E (lifted F))
 (lifted_scoped P (Succ (Add n d)) (Succ (Add k d)) (lifted F)).
Lemma linked_rename P d n k E F rho : rename_formula rho (linked P d n k E F)=
 linked (rename_parameters rho P) (rename_term rho d) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho F).
Proof. unfold linked;cbn [rename_formula];rewrite represented_rename,lifted_scoped_rename,!lifted_rename;reflexivity. Qed.
Definition with_next G P d n k E L F D (HM:derives G (conditions P))
 (HF:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Map [L;F]))
 (HR:derives G (represented P (Succ d) E (lifted D)))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (environments P) L D))
 (HC:derives G (lifted_scoped P (Succ (Add n d)) (Succ (Add k d)) (lifted D))) :
 derives G (linked P d n k E F).
Proof.
 assert (EQ:derives G (Eq D F)).
 { eapply ArithmeticRawEnvironmentLaws.shift_unique;
   [exact (output_model G P HM)|exact (raw_model G P HM)|exact (ArithmeticRawReplacementTotalOperations.map_fact G P L D HM HS)|exact HF]. }
 assert (EL:derives G (Eq (lifted D) (lifted F))) by (apply binary_equal;[exact EQ|apply eq_reflexivity]).
 apply and_intro.
 - exact (ArithmeticIteratedEnvironmentZero.output_equal G (environments P) (Succ d) E (lifted D) (lifted F) EL HR).
 - eapply ArithmeticFactTransport.transport;[|exact HC].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EL|exact tt]]].
Defined.
Definition advance G P d n k E L F (HM:derives G (conditions P))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (HE:derives G (base_scoped P n k E)) (HR:derives G (represented P d E L))
 (HF:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Map [L;F])) :
 derives G (linked P d n k E F).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticRawReplacementProgram.fact_rename in PF;cbn [map rename_term] in PF;rewrite bound_rename in PF.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentNext.construct_next G (environments P) d n k E L (environment_conditions G P HM) HD HE HR)|].
 unfold shift_formula;rewrite linked_rename.
 eapply with_next;[relax PM|relax PF| | |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.

End ArithmeticRawIteratedEnvironment.
