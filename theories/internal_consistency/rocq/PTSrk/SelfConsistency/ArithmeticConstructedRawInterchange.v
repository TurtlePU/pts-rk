(** Construct and hide the auxiliary interchange models. The public package retains one actual original completion model and the beta law for all ordinary inputs; existing raw-totality conditions and input source capacities stay explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeModels ArithmeticRawInterchangePublicSyntax ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentSetup.
Module ArithmeticConstructedRawInterchange.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeModelSyntax.ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangePublicSyntax.ArithmeticRawInterchangePublicSyntax.
Definition from_models G Q A R H U J K
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HP:derives G (ArithmeticRawInterchangeModelSyntax.point Q H U J K))
 (BU:derives G (Le U (cap Q))) : derives G (package Q A R).
Proof.
 eapply introduce;[exact BU|apply and_intro].
 - eapply and_left;eapply and_right;exact HP.
 - eapply prove_law;exact (ArithmeticRawInterchangeModels.ready G Q A R H U J K HQ HR HB HC HP).
Defined.
Definition construct G Q A R
 (HQ:derives G (ArithmeticRawReplacementTotalSetup.conditions Q))
 (HR:derives G (ArithmeticCheckerFacts.model A R (Succ A)))
 (HB:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)))
 (HC:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q))) :
 derives G (package Q A R).
Proof.
 pose proof (push 4 (cap Q) G _ HQ) as PQ;unfold raise in PQ;rewrite ArithmeticRawReplacementTotalSetup.conditions_rename in PQ.
 pose proof (push 4 (cap Q) G _ HR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR;cbn [rename_term] in PR.
 pose proof (push 4 (cap Q) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 4 (cap Q) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite invoke_rename in PC;cbn [map] in PC.
 pose proof (ArithmeticRawInterchangeModels.construct G Q) as EX.
 unfold ArithmeticRawInterchangeModelSyntax.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite package_rename.
 eapply (from_models _ (ArithmeticRawReplacementTotalSetup.up_parameters 4 Q) (up 4 A) (up 4 R) (Var 3) (Var 2) (Var 1) (Var 0));
 [relax PQ|relax PR|relax PB|relax PC|apply here|].
 pose proof (variable_bound 4 (cap Q) G 2 ltac:(lia)) as BU.
 unfold up in BU;rewrite cap_rename in BU;apply under;exact BU.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 22
 (let E:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) in
 let Q:=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters E (Var 4) (Var 3) (Var 2) in
 let A:=Var 1 in let R:=Var 0 in
 Imp (ArithmeticRawReplacementTotalSetup.conditions Q)
 (Imp (ArithmeticCheckerFacts.model A R (Succ A))
 (Imp (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q))
 (Imp (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q))
 (package Q A R))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 22 apply all_intro;do 4 apply imp_intro;eapply construct;
 [apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticConstructedRawInterchange.
