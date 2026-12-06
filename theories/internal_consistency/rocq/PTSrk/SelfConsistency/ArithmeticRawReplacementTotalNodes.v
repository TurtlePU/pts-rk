(** Combine two constructed child witnesses into each original annotated node and its actual original Scope. Both binders and application share the envelope and witness-elimination proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations ArithmeticRawReplacementTotalBounds ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticScopeConstructors.
Module ArithmeticRawReplacementTotalNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations.ArithmeticRawReplacementTotalOperations.
Definition body_environment q L F:=match q with AppNode=>L|_=>binary GExtend F (unary TVar Zero) end.
Definition link q P L F:=match q with AppNode=>Eq Zero Zero|_=>
 ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Map [L;F] end.
Lemma body_environment_rename q L F f : rename_term f (body_environment q L F)=body_environment q (rename_term f L) (rename_term f F).
Proof. destruct q;unfold body_environment;rewrite ?binary_rename,?unary_rename;reflexivity. Qed.
Lemma link_rename q P L F f : rename_formula f (link q P L F)=link q (rename_parameters f P) (rename_term f L) (rename_term f F).
Proof. destruct q;unfold link;try (rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [rename_term];rewrite bound_rename);reflexivity. Qed.
Definition values G q P m n L F a b x y (HM:derives G (conditions P))
 (HT:derives G (source P m (binary (tag q) a b))) (HL:derives G (lifted_scoped P n m L))
 (HR:derives G (link q P L F))
 (HA:derives G (envelope (power P m a) x)) (RA:derives G (output P n L a x)) (SA:derives G (scoped P n x))
 (HB:derives G (envelope (power P (next q m) b) y))
 (RB:derives G (output P (next q n) (body_environment q L F) b y)) (SB:derives G (scoped P (next q n) y)) :
 derives G (certificate P m n L (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticRawReplacementTotalBounds.node_envelope G (environment_bound P) q m a b x y HA HB) as HV.
 eapply introduce;[exact HV| |].
 - destruct q.
   + eapply ArithmeticRawReplacementConstructors.replace_product;
     [exact (raw_model G P HM)|exact RA|exact HR|exact RB|exact (head_bound G P m n L _ _ HT HL HV)].
   + eapply ArithmeticRawReplacementConstructors.replace_lambda;
     [exact (raw_model G P HM)|exact RA|exact HR|exact RB|exact (head_bound G P m n L _ _ HT HL HV)].
   + eapply ArithmeticRawReplacementConstructors.replace_application;
     [exact (raw_model G P HM)|exact RA|exact RB|exact (head_bound G P m n L _ _ HT HL HV)].
 - eapply ArithmeticScopeConstructors.node;[exact (output_model G P HM)|exact SA|exact SB|].
   exact (scope_bound G P m n _ _ HT (lifted_field G P n m L 0 HL) HV).
Defined.
Definition with_first G q P m n L F a b x (HM:derives G (conditions P))
 (HT:derives G (source P m (binary (tag q) a b))) (HL:derives G (lifted_scoped P n m L))
 (HR:derives G (link q P L F))
 (HA:derives G (envelope (power P m a) x)) (RA:derives G (output P n L a x)) (SA:derives G (scoped P n x))
 (HB:derives G (certificate P (next q m) (next q n) (body_environment q L F) b)) :
 derives G (certificate P m n L (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite source_rename,binary_rename in PT.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite lifted_scoped_rename in PL.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite link_rename in PR.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite envelope_rename,power_rename in PA.
 pose proof (renaming _ _ Datatypes.S RA) as PRA;rewrite output_rename in PRA.
 pose proof (renaming _ _ Datatypes.S SA) as PSA;rewrite scoped_rename in PSA.
 eapply ex_elim;[exact HB|].
 unfold shift_formula;rewrite certificate_rename,binary_rename.
 eapply values;[relax PM|relax PT|relax PL|relax PR|relax PA|relax PRA|relax PSA| | |].
 - destruct q;cbn [next body_environment];eapply and_left;eapply and_right;apply here.
 - destruct q;cbn [next body_environment];eapply and_left;eapply and_right;eapply and_right;apply here.
 - destruct q;cbn [next body_environment];eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition node_total G q P m n L F a b (HM:derives G (conditions P))
 (HT:derives G (source P m (binary (tag q) a b))) (HL:derives G (lifted_scoped P n m L))
 (HR:derives G (link q P L F))
 (HA:derives G (certificate P m n L a))
 (HB:derives G (certificate P (next q m) (next q n) (body_environment q L F) b)) :
 derives G (certificate P m n L (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite source_rename,binary_rename in PT.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite lifted_scoped_rename in PL.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite link_rename in PR.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite certificate_rename,!next_rename,body_environment_rename in PB.
 eapply ex_elim;[exact HA|].
 unfold shift_formula;rewrite certificate_rename,binary_rename.
 eapply with_first;[relax PM|relax PT|relax PL|relax PR| | | |relax PB].
 - destruct q;cbn [next body_environment];eapply and_left;eapply and_right;apply here.
 - destruct q;cbn [next body_environment];eapply and_left;eapply and_right;eapply and_right;apply here.
 - destruct q;cbn [next body_environment];eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.

End ArithmeticRawReplacementTotalNodes.
