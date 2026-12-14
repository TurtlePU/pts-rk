(** Construct the four actual auxiliary tables internally; the ready theorem derives every new numerical condition and reconstructs the literal interchange setup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeSetup ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentSetup ArithmeticOriginalModelExistence ArithmeticHereditaryFacts ArithmeticEnvironmentMapProgram ArithmeticFiniteSetActions ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentMapSetup ArithmeticIdentityAlignmentSyntax ArithmeticMappedLookupConstruction.
Module ArithmeticRawInterchangeModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeModelSyntax.ArithmeticRawInterchangeModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition from_models G Q H U J K
 (MH:derives G (worker Q H))
 (MU:derives G (completion Q U))
 (MJ:derives G (mapping Q U J))
 (MK:derives G (lookup Q K))
 (BH:derives G (Le H (cap Q)))
 (BU:derives G (Le U (cap Q)))
 (BJ:derives G (Le J (cap Q)))
 (BK:derives G (Le K (cap Q))) : derives G (package Q).
Proof.
 eapply introduce;[exact BH|exact BU|exact BJ|exact BK|].
 apply and_intro;[exact MH|apply and_intro;[exact MU|apply and_intro;[exact MJ|exact MK]]].
Defined.
Definition after_mapping G Q H U J
 (MH:derives G (worker Q H))
 (MU:derives G (completion Q U))
 (MJ:derives G (mapping Q U J))
 (BH:derives G (Le H (cap Q)))
 (BU:derives G (Le U (cap Q)))
 (BJ:derives G (Le J (cap Q))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite worker_rename in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite cap_rename in PBH.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite cap_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite mapping_rename in PMJ.
 pose proof (renaming _ _ Datatypes.S BJ) as PBJ;cbn [rename_formula] in PBJ;rewrite cap_rename in PBJ.
 pose proof (ArithmeticHereditaryFacts.exists_model G (lookup_size Q) (ArithmeticRawReplacementTotalSetup.syntax_table Q) (Succ (size Q)) (Succ (lookup_size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PMH|relax PMU|relax PMJ|eapply and_right;apply here|relax PBH|relax PBU|relax PBJ|].
 eapply transitive;[eapply and_left;apply here|apply lookup_capacity].
Defined.
Definition after_completion G Q H U
 (MH:derives G (worker Q H))
 (MU:derives G (completion Q U))
 (BH:derives G (Le H (cap Q)))
 (BU:derives G (Le U (cap Q))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite worker_rename in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite cap_rename in PBH.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite completion_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite cap_rename in PBU.
 pose proof (ArithmeticEnvironmentMapProgram.exists_model G (map_size Q) U (Succ (completion_size Q)) (Succ (map_size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_mapping;[relax PMH|relax PMU|eapply and_right;apply here|relax PBH|relax PBU|].
 eapply transitive;[eapply and_left;apply here|apply mapping_capacity].
Defined.
Definition after_worker G Q H
 (MH:derives G (worker Q H))
 (BH:derives G (Le H (cap Q))) : derives G (package Q).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite worker_rename in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite cap_rename in PBH.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (completion_size Q) (Succ (completion_size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_completion;[relax PMH|eapply and_right;apply here|relax PBH|].
 eapply transitive;[eapply and_left;apply here|apply completion_capacity].
Defined.
Definition construct G Q

 : derives G (package Q).
Proof.
 pose proof (ArithmeticHereditaryFacts.exists_model G (size Q) (ArithmeticRawReplacementTotalSetup.syntax_table Q) (Succ (size Q)) (Succ (size Q))) as EX.
 unfold BEx,shift_term,capacity in EX;cbn [rename_term] in EX;rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_worker;[eapply and_right;apply here|].
 eapply transitive;[eapply and_left;apply here|apply worker_capacity].
Defined.
Definition ready G Q A R H U J K
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HP:derives G (point Q H U J K)) :
 derives G (ArithmeticRawInterchangeSetup.conditions (instance Q A R H U J K)).
Proof.
 pose proof (and_left _ _ _ HP) as MH.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MU.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as MJ.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as MK.
 apply and_intro;[exact HQ|apply and_intro;[|apply and_intro;[exact HR|apply and_intro;assumption]]].
 apply and_intro;[apply and_intro|].
 - apply and_intro;[exact (ArithmeticRawReplacementTotalSetup.output_model G Q HQ)|].
   apply and_intro;[exact MH|apply and_intro;[exact MU|apply and_intro;[exact MJ|]]].
   apply and_intro;[apply extend_right|apply and_intro].
   + eapply transitive;[apply extend_right|apply extend_left].
   + apply extend_right.
 - apply extend_left.
 - apply and_intro.
   + eapply transitive;[apply extend_right|eapply transitive;apply extend_left].
   + apply and_intro;[exact MK|apply reflexive].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 20
 (let E:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) in
 let Q:=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters E (Var 2) (Var 1) (Var 0) in package Q).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 20 apply all_intro;apply construct. Defined.

End ArithmeticRawInterchangeModels.
