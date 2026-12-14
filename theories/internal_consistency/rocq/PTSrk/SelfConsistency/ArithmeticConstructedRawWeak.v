(** Construct both retained models and their universal raw WeakTarget law from actual source/raw-totality models and explicit numerical source capacities. No weak-step transport or target substitution is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakTransport ArithmeticRawReplacementTotalSetup ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangePublicSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticWitnessAssignments ArithmeticRawWeakModelSyntax ArithmeticNormalizedModelExistence ArithmeticConstructedRawInterchange ArithmeticIteratedEnvironmentSetup.
Module ArithmeticConstructedRawWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawWeakModelSyntax.ArithmeticRawWeakModelSyntax.
Definition from_models G Q A R N U M
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HN:derives G (ArithmeticNormalizedFacts.model A R (Succ A) N (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HU:derives G (ArithmeticRawInterchangePublicSyntax.output Q A R U))
 (BU:derives G (Le U (ArithmeticRawInterchangeModelSyntax.cap Q)))
 (HM:derives G (normalized Q U M))
 (BM:derives G (Le M (ArithmeticFiniteSetActions.capacity (Succ (size Q))))) : derives G (package Q A R N).
Proof.
 eapply introduce;[exact BU|exact BM|].
 apply and_intro;[eapply and_left;exact HU|apply and_intro;[exact HM|]].
 apply ArithmeticRawWeakTransport.all_transport.
 apply and_intro;[exact HQ|apply and_intro;[exact HR|apply and_intro;[exact HN|apply and_intro;[exact HB|apply and_intro;[exact HC|apply and_intro;[eapply and_left;exact HU|apply and_intro;[eapply and_right;exact HU|exact HM]]]]]]].
Defined.
Definition with_completion G Q A R N U
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HN:derives G (ArithmeticNormalizedFacts.model A R (Succ A) N (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HU:derives G (ArithmeticRawInterchangePublicSyntax.output Q A R U))
 (BU:derives G (Le U (ArithmeticRawInterchangeModelSyntax.cap Q))) : derives G (package Q A R N).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticRawReplacementTotalSetup.conditions_rename in PHQ;cbn [map rename_term] in PHQ;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticCheckerFacts.model_rename in PHR;cbn [map rename_term] in PHR;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite ArithmeticNormalizedFacts.model_rename in PHN;cbn [map rename_term] in PHN;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHN.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite invoke_rename in PHC;cbn [map rename_term] in PHC;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite ArithmeticRawInterchangePublicSyntax.output_rename in PHU;cbn [map rename_term] in PHU;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;cbn [map rename_term] in PBU;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PBU.

 pose proof (ArithmeticNormalizedModelExistence.exists_model G (size Q) U (Succ (ArithmeticRawInterchangeModelSyntax.completion_size Q)) (Succ (size Q))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !size_rename,ArithmeticRawInterchangeModelSyntax.completion_size_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PHQ|relax PHR|relax PHN|relax PHB|relax PHC|relax PHU|relax PBU|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G Q A R N
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HN:derives G (ArithmeticNormalizedFacts.model A R (Succ A) N (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q))) : derives G (package Q A R N).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticRawReplacementTotalSetup.conditions_rename in PHQ;cbn [map rename_term] in PHQ;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticCheckerFacts.model_rename in PHR;cbn [map rename_term] in PHR;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite ArithmeticNormalizedFacts.model_rename in PHN;cbn [map rename_term] in PHN;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHN.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite invoke_rename in PHC;cbn [map rename_term] in PHC;rewrite ?ArithmeticRawInterchangeModelSyntax.cap_rename in PHC.

 pose proof (ArithmeticConstructedRawInterchange.construct G Q A R HQ HR HB HC) as EX.
 unfold ArithmeticRawInterchangePublicSyntax.package,BEx,shift_term in EX;rewrite ArithmeticRawInterchangeModelSyntax.cap_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply with_completion;[relax PHQ|relax PHR|relax PHN|relax PHB|relax PHC|eapply and_right;apply here|].
 eapply and_left;apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 23
 (let E:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) in
 let Q:=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters E (Var 5) (Var 4) (Var 3) in
 let A:=Var 2 in let R:=Var 1 in let N:=Var 0 in
 Imp (ArithmeticRawReplacementTotalSetup.conditions Q)
 (Imp (ArithmeticCheckerFacts.model A R (Succ A))
 (Imp (ArithmeticNormalizedFacts.model A R (Succ A) N (Succ A))
 (Imp (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q))
 (Imp (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q))
 (package Q A R N)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 23 apply all_intro;do 5 apply imp_intro;eapply construct;
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticConstructedRawWeak.
