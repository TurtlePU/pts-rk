(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticRawReplacementInversion ArithmeticRawReplacementFunctionLeaves ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNaturalFunctionality ArithmeticEnvironmentInsertionLookup ArithmeticInsertionLookupSyntax ArithmeticScopeViews.
Module ArithmeticRawSingleLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Import ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition variable_get G P n E a i x (HM:derives G (conditions P))
 (HN:derives G (input P Natural [a;i]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x])) :
 derives G (environment P ArithmeticHereditaryProgram.EnvGet [E;i;x]).
Proof.
 apply raw_get;[exact HM|].
 pose proof (push 5 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (raw_bound P) G _ HN) as PN;unfold raise in PN;rewrite input_rename in PN;cbn [map] in PN.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticRawReplacementInversion.replace_invert G TVar _ _ _ _ _ n E a x (raw_model G P HM) HR)];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite raw_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticRawReplacementProgram.variable_rule (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;x] 1 eq_refl (here _ _)) as HE;
 pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticRawReplacementProgram.variable_rule (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;x] 2 eq_refl (here _ _)) as HA;
 pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticRawReplacementProgram.variable_rule (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;x] 3 eq_refl (here _ _)) as HV;
 pose proof (recursive_premise C ArithmeticRawReplacementProgram.variable_rule (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x]) 0
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
 pose proof (external_premise C ArithmeticRawReplacementProgram.variable_rule (input_table P) (Succ (input_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HY end.
 cbn [nth] in HA;unfold up in HA;rewrite unary_rename in HA.
 pose proof (ArithmeticTreeDeductions.unary_injective _ TVar _ _ HA) as EA.
 match goal with |-derives ?C _=>
 assert (NI:derives C (input (up_parameters 5 P) Natural [up 5 a;Var 3])) by
 (eapply transport;[|exact HY];split;[exact EA|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 5 a) (up 5 i) (Var 3)
 (input_model C _ (under _ _ _ PM)) (under _ _ _ PN) NI) as EI end.
 eapply transport;[|exact HG].
 split;[exact HE|split;[apply symmetry;exact EI|split;[exact HV|exact tt]]].
Defined.
Definition inserted_lookup G P n k I E i a (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HS:derives G (scoped P n I))
 (HE:derives G (inserted P k I E)) (HN:derives G (input P Natural [a;i]))
 (HK:derives G (Le k n)) (BI:derives G (Le (Succ i) n)) (BE:derives G (Le E (raw_bound P))) :
 derives G (ArithmeticInsertionLookupSyntax.result (compare_bound P) (compare_table P) k E i (unary TVar a)).
Proof.
 eapply ArithmeticEnvironmentInsertionLookup.lookup_transport;
 [exact (lookup_model G P HM)|exact (comparison_model G P HM)|exact (insertion_model G P HM)|exact (comparison_capacity G P HM)| | |exact HE|exact (identity_get G P n I i a HM HI HS HN BI)].
 - eapply transitive;[exact HK|eapply transitive;[exact (environment_field G P ArithmeticHereditaryProgram.Identity [n;I] 0 HI)|exact (lookup_inclusion G P HM)]].
 - eapply transitive;[exact BE|eapply transitive;[exact (raw_inclusion G P HM)|exact (lookup_inclusion G P HM)]].
Defined.
Definition below G P n k I E a i x (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E)) (HK:derives G (Le k n))
 (HN:derives G (input P Natural [a;i])) (BI:derives G (Le (Succ i) k))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x])) : derives G (Eq x (unary TVar a)).
Proof.
 eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;
 [exact (comparison_model G P HM)|eapply environment_comparison;[exact HM|exact (variable_get G P n E a i x HM HN HR)]|].
 eapply imp_elim;[eapply and_left;exact (inserted_lookup G P n k I E i a HM HI HC HE HN HK (transitive _ _ _ _ BI HK) (raw_field G P _ _ 1 HR))|exact BI].
Defined.
Definition above G P n k I E a i b x (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E)) (HK:derives G (Le k n))
 (HN:derives G (input P Natural [a;Succ i])) (HB:derives G (input P Natural [b;i]))
 (BI:derives G (Le k i)) (HS:derives G (input P Scope [Succ n;unary TVar a]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x])) : derives G (Eq x (unary TVar b)).
Proof.
 assert (BN:derives G (Le (Succ i) n)) by
 (apply reflects;eapply ArithmeticScopeViews.variable_bound;[exact (input_model G P HM)|exact HS|exact HN]).
 eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;
 [exact (comparison_model G P HM)|eapply environment_comparison;[exact HM|exact (variable_get G P n E a (Succ i) x HM HN HR)]|].
 eapply imp_elim;[eapply and_right;exact (inserted_lookup G P n k I E i b HM HI HC HE HB HK BN (raw_field G P _ _ 1 HR))|exact BI].
Defined.
Definition selected G P n k E u a x (HM:derives G (conditions P))
 (HN:derives G (input P Natural [a;k])) (HG:derives G (lookup P E k u))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x])) : derives G (Eq x u).
Proof. eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;
 [exact (lookup_model G P HM)|eapply environment_lookup;[exact HM|exact (variable_get G P n E a k x HM HN HR)]|exact HG]. Defined.
End ArithmeticRawSingleLeaves.
Print Assumptions ArithmeticRawSingleLeaves.below.
Print Assumptions ArithmeticRawSingleLeaves.above.
Print Assumptions ArithmeticRawSingleLeaves.selected.
