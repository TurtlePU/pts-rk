(** Construct all three new finite tables internally from the existing iterated-environment conditions. Their code bounds are explicit; no raw-totality or semantic premise is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalModelSyntax ArithmeticIteratedEnvironmentSetup ArithmeticOriginalModelExistence ArithmeticRawReplacementProgram ArithmeticHereditaryFacts ArithmeticFiniteSetActions.
Module ArithmeticRawReplacementTotalModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalModelSyntax.ArithmeticRawReplacementTotalModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition from_models G Q H S T (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions Q)) (MH:derives G (ArithmeticHereditaryFacts.model (lookup_size Q) (ArithmeticIteratedEnvironmentSetup.completion_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.completion_bound Q)) H (Succ (lookup_size Q)))) (MS:derives G (ArithmeticCheckerFacts.model (size Q) S (Succ (size Q)))) (MT:derives G (ArithmeticRawReplacementProgram.model (size Q) S (Succ (size Q)) T (Succ (size Q)))) (BH:derives G (Le H (cap Q))) (BS:derives G (Le S (cap Q))) (BT:derives G (Le T (cap Q))) : derives G (package Q).
Proof.
 eapply introduce;[exact BH|exact BS|exact BT|].
 apply and_intro;[exact HM|apply and_intro;[exact MH|apply and_intro;[exact MS|exact MT]]].
Defined.
Definition after_original G Q H S (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions Q)) (MH:derives G (ArithmeticHereditaryFacts.model (lookup_size Q) (ArithmeticIteratedEnvironmentSetup.completion_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.completion_bound Q)) H (Succ (lookup_size Q)))) (MS:derives G (ArithmeticCheckerFacts.model (size Q) S (Succ (size Q)))) (BH:derives G (Le H (cap Q))) (BS:derives G (Le S (cap Q))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticIteratedEnvironmentSetup.conditions_rename in PM;cbn [rename_formula rename_term] in PM;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PM.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH;cbn [rename_formula rename_term] in PH;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PH.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS;cbn [rename_formula rename_term] in PS;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PS.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula rename_term] in PBH;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula rename_term] in PBS;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PBS.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (size Q) S (Succ (size Q)) (Succ (size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PM|relax PH|relax PS|eapply and_right;apply here|relax PBH|relax PBS|eapply and_left;apply here].
Defined.
Definition after_lookup G Q H (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions Q)) (MH:derives G (ArithmeticHereditaryFacts.model (lookup_size Q) (ArithmeticIteratedEnvironmentSetup.completion_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.completion_bound Q)) H (Succ (lookup_size Q)))) (BH:derives G (Le H (cap Q))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticIteratedEnvironmentSetup.conditions_rename in PM;cbn [rename_formula rename_term] in PM;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PM.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH;cbn [rename_formula rename_term] in PH;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula rename_term] in PBH;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PBH.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (size Q) (Succ (size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_original;[relax PM|relax PH|eapply and_right;apply here|relax PBH|eapply and_left;apply here].
Defined.
Definition construct G Q (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions Q)) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticIteratedEnvironmentSetup.conditions_rename in PM;cbn [rename_formula rename_term] in PM;rewrite ?lookup_size_rename,?size_rename,?cap_rename in PM.
 pose proof (ArithmeticHereditaryFacts.exists_model G (lookup_size Q) (ArithmeticIteratedEnvironmentSetup.completion_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.completion_bound Q)) (Succ (lookup_size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?lookup_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_lookup;[relax PM|eapply and_right;apply here|].
 eapply transitive;[eapply and_left;apply here|apply lookup_capacity].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 17
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in
 Imp (ArithmeticIteratedEnvironmentSetup.conditions Q) (package Q)).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 17 apply all_intro;apply imp_intro;apply construct;apply here. Defined.

End ArithmeticRawReplacementTotalModels.
