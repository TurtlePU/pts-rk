(** Construct raw replacement and original output scope for both leaves. Variables use the existing internally proved environment lookup totality, then transfer its actual witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations ArithmeticRawReplacementConstructors ArithmeticRawSubstitutionBounds ArithmeticScopeConstructors ArithmeticEnvironmentLookupTotality ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticRawReplacementTotalLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations.ArithmeticRawReplacementTotalOperations.
Definition sort_value G P m n L a i (HM:derives G (conditions P))
 (HT:derives G (source P m (unary TSort a))) (HL:derives G (lifted_scoped P n m L))
 (HN:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Natural [a;i])) :
 derives G (certificate P m n L (unary TSort a)).
Proof.
 assert (HV:derives G (envelope (power P m (unary TSort a)) (unary TSort a))) by
 (apply ArithmeticRawSubstitutionBounds.input_envelope).
 assert (HS:derives G (scoped P n (unary TSort a))).
 { eapply (ArithmeticScopeConstructors.leaf G false _ _ n a i);
 [exact (output_model G P HM)|exact (export_source G P Natural [a;i] HM HN)|apply eq_reflexivity|].
 exact (scope_bound G P m n (unary TSort a) (unary TSort a) HT (lifted_field G P n m L 0 HL) HV). }
 eapply introduce;[exact HV| |exact HS].
 eapply ArithmeticRawReplacementConstructors.replace_sort;
 [exact (raw_model G P HM)|exact HS|exact (head_bound G P m n L (unary TSort a) (unary TSort a) HT HL HV)].
Defined.
Definition variable_value G P m n L a i v (HM:derives G (conditions P))
 (HT:derives G (source P m (unary TVar a))) (HL:derives G (lifted_scoped P n m L))
 (HN:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Natural [a;i]))
 (BV:derives G (Le v (environment_bound P)))
 (HG:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [L;i;v])) :
 derives G (certificate P m n L (unary TVar a)).
Proof.
 assert (HV:derives G (envelope (power P m (unary TVar a)) v)) by
 (apply ArithmeticRawSubstitutionBounds.replacement_envelope;exact BV).
 eapply introduce;[exact HV| |exact (lookup_scope G P L n m i v HM HL HG)].
 eapply ArithmeticRawReplacementConstructors.replace_variable;
 [exact (raw_model G P HM)|exact (lookup_raw G P L i v HM HG)|exact (export_source G P Natural [a;i] HM HN)|
 exact (head_bound G P m n L (unary TVar a) v HT HL HV)].
Defined.
Definition variable G P m n L a i (HM:derives G (conditions P))
 (HT:derives G (source P m (unary TVar a))) (HL:derives G (lifted_scoped P n m L))
 (HN:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Natural [a;i]))
 (HI:derives G (Le (Succ i) m)) : derives G (certificate P m n L (unary TVar a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite source_rename,unary_rename in PT.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite lifted_scoped_rename in PL.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticCheckerFacts.fact_rename in PN;cbn [List.map rename_term] in PN.
 eapply ex_elim;[exact (ArithmeticEnvironmentLookupTotality.lookup_total G (environment_bound P) (completion_table P) (Succ (completion_bound P))
 (ArithmeticIteratedEnvironmentSetup.target_table (environments P)) (lookup_bound P) (lookup_table P) L n m i
 (ArithmeticIteratedEnvironmentSetup.target_model G _ (environment_conditions G P HM)) (lookup_model G P HM)
 (ArithmeticOrderDeductions.reflexive G (lookup_bound P)) HL HI)|].
 unfold shift_formula;rewrite certificate_rename,unary_rename.
 eapply variable_value;[relax PM|relax PT|relax PL|relax PN|eapply and_left;apply here|eapply and_right;apply here].
Defined.

End ArithmeticRawReplacementTotalLeaves.
