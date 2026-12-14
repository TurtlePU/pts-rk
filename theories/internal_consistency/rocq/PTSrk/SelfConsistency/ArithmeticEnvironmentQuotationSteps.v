(** Quotation of literal normal-environment clauses. The original entry ReadN witness and its bound are derived by normal quotation, then inserted into the paired graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticEnvironmentInvariantProgram ArithmeticNormalizedProgram ArithmeticQuoteOutputSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticQuoteEnvelopes.
Module ArithmeticEnvironmentQuotationSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentQuotationSyntax.ArithmeticEnvironmentQuotationSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition extend G P n E t (HM:derives G (conditions P))
 (HP:derives G (output P n E)) (HT:derives G (normal P n t))
 (HN:derives G (Le n (environment_bound P)))
 (HE:derives G (Le (binary GExtend E t) (environment_bound P))) :
 derives G (output P n (binary GExtend E t)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite output_rename in PP.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula rename_term] in PN.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 eapply ex_elim;[exact (quote G P n t HM HT)|].
 unfold shift_formula;rewrite output_rename,binary_rename.
 match goal with |-derives ?C _=>
 assert (HF:derives C (entry (rename_parameters Datatypes.S P) (shift_term n) (shift_term t) (Var 0)))
   by (eapply and_right;eapply and_right;apply here)
 end.
 eapply ArithmeticEnvironmentReadbackConstructors.extension;
 [apply output_model;relax PM|relax PP|exact HF| |].
 - apply reflects;exact (field_bound _ (shift_term (readback_table P)) (Succ (readback_bound (rename_parameters Datatypes.S P)))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [shift_term n;shift_term t;Var 0;shift_term t] 2 HF).
 - eapply head_bound;[relax PN|relax PE].
Defined.
Definition empty_step G P E n (HM:derives G (conditions P))
 (HN:derives G (Le n (environment_bound P))) (HE:derives G (Le E (environment_bound P))) :
 branch (ArithmeticEnvironmentInvariantProgram.empty_rule) G (environment_bound P) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) (output P n E).
Proof.
 pose proof (push 1 (environment_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 1 (environment_bound P) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula] in PHN.
 pose proof (push 1 (environment_bound P) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula] in PHE.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticEnvironmentInvariantProgram.empty_rule) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P)) Context [Var 0;atom GEmpty] [n;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticEnvironmentInvariantProgram.empty_rule) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P)) Context [Var 0;atom GEmpty] [n;E] 1 eq_refl (here _ _)) as EE
 end.
 cbn [nth] in EN,EE.
 match goal with |-derives ?C _=>assert (HF:derives C (output (up_parameters 1 P) (up 1 n) (atom GEmpty))) end.
 { eapply ArithmeticEnvironmentReadbackConstructors.empty;[apply output_model;relax PHM|].
   eapply head_bound;[relax PHN|eapply left_equality;[apply symmetry;exact EE|relax PHE]]. }
 eapply transport;[|exact HF];split;[apply eq_reflexivity|split;[exact EE|split;[exact EE|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition extension_step G P E n (HM:derives G (conditions P))
 (HP:derives G (before (property P) E))
 (HN:derives G (Le n (environment_bound P))) (HE:derives G (Le E (environment_bound P))) :
 branch (ArithmeticEnvironmentInvariantProgram.extension_rule Lookup) G (environment_bound P) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) (output P n E).
Proof.
 pose proof (push 3 (environment_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 3 (environment_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 3 (environment_bound P) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula] in PHN.
 pose proof (push 3 (environment_bound P) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula] in PHE.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticEnvironmentInvariantProgram.extension_rule Lookup) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P)) Context [Var 0;binary GExtend (Var 1) (Var 2)] [n;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticEnvironmentInvariantProgram.extension_rule Lookup) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P)) Context [Var 0;binary GExtend (Var 1) (Var 2)] [n;E] 1 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise C (ArithmeticEnvironmentInvariantProgram.extension_rule Lookup) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
 pose proof (external_premise C (ArithmeticEnvironmentInvariantProgram.extension_rule Lookup) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) 0 Lookup [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HR
 end.
 cbn [nth] in EN,EE.
 match goal with |-derives ?C _=>assert (HF:derives C (output (up_parameters 3 P) (Var 0) (binary GExtend (Var 1) (Var 2)))) end.
 { eapply extend;[relax PHM| |exact HR| |].
   - eapply use_at;[eapply prior_value;[relax PHP|eapply right_equality;[exact EE|apply first_bound]]|exact HT].
   - eapply left_equality;[apply symmetry;exact EN|relax PHN].
   - eapply left_equality;[apply symmetry;exact EE|relax PHE]. }
 eapply transport;[|exact HF];split;[exact EN|split;[exact EE|split;[exact EE|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticEnvironmentQuotationSteps.
