(** Literal empty and extension constructors for paired environment readbacks; every entry carries an actual bounded original readback certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackProgram ArithmeticHornInstanceSyntax.
Module ArithmeticEnvironmentReadbackConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticEnvironmentReadbackProgram.ArithmeticEnvironmentReadbackProgram.
Definition head_field G W n E F b i (HB:derives G (Le (query n E F b) W)) : derives G (Le (nth i [n;E;F;b] Zero) W).
Proof. eapply transitive;[apply call_field|exact HB]. Defined.
Definition empty G W T d L n b (HM:derives G (model W T d L (Succ W)))
 (HB:derives G (Le (query n (atom GEmpty) (atom GEmpty) b) W)) : derives G (fact L (Succ W) n (atom GEmpty) (atom GEmpty) b).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program empty_rule 0 W T d L (Succ W) (fun z=>match z with 0=>n|_=>b end));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
 intros [|[|z]] Hz;try (cbn in Hz;exfalso;lia).
 - exact (head_field G W n (atom GEmpty) (atom GEmpty) b 0 HB).
 - exact (head_field G W n (atom GEmpty) (atom GEmpty) b 3 HB).
Defined.
Definition extension G W T d L n E F b t v c (HM:derives G (model W T d L (Succ W)))
 (HP:derives G (fact L (Succ W) n E F b))
 (HR:derives G (ArithmeticCheckerFacts.fact T d (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v]))
 (HC:derives G (Le c b))
 (HB:derives G (Le (query n (binary GExtend E t) (binary GExtend F v) b) W)) :
 derives G (fact L (Succ W) n (binary GExtend E t) (binary GExtend F v) b).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program extension_rule 1 W T d L (Succ W)
 (fun z=>match z with 0=>n|1=>E|2=>F|3=>b|4=>t|5=>v|_=>c end));
 [reflexivity|exact HM| |apply eq_reflexivity|apply and_intro;[exact HC|apply eq_reflexivity]| | |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W n _ _ b 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W n _ _ b 1 HB)].
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W n _ _ b 2 HB)].
   + exact (head_field G W n _ _ b 3 HB).
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W n _ _ b 1 HB)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W n _ _ b 2 HB)].
   + eapply transitive;[exact HC|exact (head_field G W n _ _ b 3 HB)].
 - change (derives G (And (inst (query n E F b) (predicate L (Succ W))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
 - change (derives G (And (inst (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [n;t;c;v]) (predicate T d)) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HR|apply eq_reflexivity].
Defined.

End ArithmeticEnvironmentReadbackConstructors.
