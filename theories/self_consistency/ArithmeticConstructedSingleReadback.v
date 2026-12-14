(** Construct both target models and actual paired singleton readback from ordinary source models, two successful Push facts and the original argument ReadN. The standard numeric identity capacities stay explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationModels ArithmeticConstructedEnvironmentQuotation ArithmeticSingleReadbackSyntax ArithmeticSingleReadbackInput ArithmeticEnvironmentReadbackProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticEnvironmentInvariantProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalEnvironmentBounds ArithmeticWitnessAssignments ArithmeticSingleReadbackOutput.
Module ArithmeticConstructedSingleReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors  ArithmeticSingleReadbackOutput.ArithmeticSingleReadbackOutput.
Definition from_models G B V W L R N A T n u v c E F U M
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
 (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (HB:derives G (ArithmeticNormalEnvironmentBounds.cover B V W L W))
 (HE:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;E]))
 (HF:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;v;F]))
 (HR:derives G (fact N (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;c;v]))
 (HQ:derives G (ArithmeticEnvironmentQuotationModels.point V R (Succ B) N L A U M))
 (BU:derives G (Le U (ArithmeticEnvironmentQuotationModels.cap V L)))
 (BM:derives G (Le M (ArithmeticEnvironmentQuotationModels.cap V L))) :
 derives G (package V R (Succ B) L n E F).
Proof.
 eapply introduce;[exact BU|exact BM|apply and_intro;[eapply and_left;exact HQ|apply and_intro;[eapply and_left;eapply and_right;exact HQ|]]].
 eapply (ArithmeticSingleReadbackInput.single_input G (ArithmeticSingleReadbackSyntax.SingleReadbackParameters B V W L R N A T U M) n u v c E F);[|exact HE|exact HF|exact HR].
 apply and_intro.
 - apply and_intro;[exact MN|apply and_intro;[exact MA|apply and_intro;[eapply and_left;exact HQ|eapply and_left;eapply and_right;exact HQ]]].
 - apply and_intro;[exact MR|apply and_intro;[exact MT|exact HB]].
Defined.
Definition construct G B V W L R N A T n u v c E F
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
 (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (HB:derives G (ArithmeticNormalEnvironmentBounds.cover B V W L W))
 (HE:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;E]))
 (HF:derives G (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;v;F]))
 (HR:derives G (fact N (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;c;v])) :
 derives G (package V R (Succ B) L n E F).
Proof.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [map rename_term] in PMN.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ MA) as PMA;unfold raise in PMA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PMA;cbn [map rename_term] in PMA.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ MT) as PMT;unfold raise in PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ HB) as PHB;unfold raise in PHB;rewrite ArithmeticNormalEnvironmentBounds.cover_rename in PHB;cbn [map rename_term] in PHB.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ HE) as PHE;unfold raise in PHE;rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap V L) G _ HR) as PHR;unfold raise in PHR;rewrite fact_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (ArithmeticConstructedEnvironmentQuotation.construct G V R (Succ B) N L A MN MA) as EX.
 unfold ArithmeticEnvironmentQuotationModels.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite package_rename;cbn [rename_term].
 eapply (from_models _ (up 2 B) (up 2 V) (up 2 W) (up 2 L) (up 2 R) (up 2 N) (up 2 A) (up 2 T)
 (up 2 n) (up 2 u) (up 2 v) (up 2 c) (up 2 E) (up 2 F) (Var 1) (Var 0));
 [relax PMR|relax PMN|relax PMA|relax PMT|relax PHB|relax PHE|relax PHF|relax PHR|apply here| |].
 - pose proof (variable_bound 2 (ArithmeticEnvironmentQuotationModels.cap V L) G 1 ltac:(lia)) as BU;unfold up in BU;rewrite ArithmeticEnvironmentQuotationModels.cap_rename in BU;relax BU.
 - pose proof (variable_bound 2 (ArithmeticEnvironmentQuotationModels.cap V L) G 0 ltac:(lia)) as BM;unfold up in BM;rewrite ArithmeticEnvironmentQuotationModels.cap_rename in BM;relax BM.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 14
 (let B:=Var 13 in let V:=Var 12 in let W:=Var 11 in let L:=Var 10 in let R:=Var 9 in let N:=Var 8 in let A:=Var 7 in let T:=Var 6 in
 let n:=Var 5 in let u:=Var 4 in let v:=Var 3 in let c:=Var 2 in let E:=Var 1 in let F:=Var 0 in
 Imp (model B R (Succ B))
 (Imp (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V))
 (Imp (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L))
 (Imp (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W))
 (Imp (ArithmeticNormalEnvironmentBounds.cover B V W L W)
 (Imp (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;E])
 (Imp (fact T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;v;F])
 (Imp (fact N (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;c;v])
 (package V R (Succ B) L n E F))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 14 apply all_intro;do 8 apply imp_intro;eapply construct;
 [do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.

End ArithmeticConstructedSingleReadback.
