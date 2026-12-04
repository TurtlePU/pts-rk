(** EA constructs both target graphs and the universal normal-environment quotation law from the original input models. No readback totality or target graph is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentQuotation ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentInvariantProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticQuoteEnvelopes ArithmeticEnvironmentQuotationModels.
Module ArithmeticConstructedEnvironmentQuotation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors  ArithmeticEnvironmentQuotationModels.ArithmeticEnvironmentQuotationModels.
Definition from_models G V R m N A J U M
 (HN:derives G (ArithmeticNormalizedFacts.model V R m N (Succ V)))
 (HJ:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup A N (Succ V) J (Succ A)))
 (HU:derives G (read_model V R m U))
 (HM:derives G (env_model V A U M))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (read_size V)))))
 (BM:derives G (Le M (ArithmeticFiniteSetActions.capacity (Succ (env_size V A))))) : derives G (package V R m N A J).
Proof.
 eapply introduce;[exact BU|exact BM|apply and_intro;[exact HU|apply and_intro;[exact HM|]]].
 apply ArithmeticEnvironmentQuotation.all_quoted.
 apply and_intro;[exact HN|apply and_intro;[exact HJ|apply and_intro;[exact HU|exact HM]]].
Defined.
Definition with_readback G V R m N A J U
 (HN:derives G (ArithmeticNormalizedFacts.model V R m N (Succ V)))
 (HJ:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup A N (Succ V) J (Succ A)))
 (HU:derives G (read_model V R m U))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (read_size V))))) : derives G (package V R m N A J).
Proof.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite ArithmeticNormalizedFacts.model_rename in PHN;cbn [rename_term] in PHN.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PHJ;cbn [rename_term] in PHJ.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite read_model_rename in PHU;cbn [rename_term] in PHU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula rename_term] in PBU;unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_term] in PBU;rewrite read_size_rename in PBU.
 pose proof (ArithmeticEnvironmentReadbackProgram.exists_model G (env_size V A) U (Succ (read_size V)) (Succ (env_size V A))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite env_size_rename,read_size_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PHN|relax PHJ|relax PHU|eapply and_right;apply here|relax PBU|eapply and_left;apply here].
Defined.
Definition construct G V R m N A J
 (HN:derives G (ArithmeticNormalizedFacts.model V R m N (Succ V)))
 (HJ:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup A N (Succ V) J (Succ A))) : derives G (package V R m N A J).
Proof.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite ArithmeticNormalizedFacts.model_rename in PHN;cbn [rename_term] in PHN.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PHJ;cbn [rename_term] in PHJ.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (read_size V) R m (Succ (read_size V))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite read_size_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply with_readback;[relax PHN|relax PHJ|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (let V:=Var 5 in let R:=Var 4 in let m:=Var 3 in let N:=Var 2 in let A:=Var 1 in let J:=Var 0 in
 Imp (ArithmeticNormalizedFacts.model V R m N (Succ V))
 (Imp (ArithmeticEnvironmentInvariantProgram.model Lookup A N (Succ V) J (Succ A)) (package V R m N A J))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 6 apply all_intro;do 2 apply imp_intro;eapply construct;[apply under,here|apply here]. Defined.

End ArithmeticConstructedEnvironmentQuotation.
