(** Complete positive-prefix branch in the common pullback interface. The original target node count is exported exactly, all carrier inequalities are derived, and the actual source normal step and bounded continuation share the fixed output models. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPullbackExport ArithmeticPositivePullback ArithmeticStandardPositiveFront ArithmeticStandardProgressSetup ArithmeticStandardProgressSyntax ArithmeticStandardExtensionSetup ArithmeticStandardProgram ArithmeticStandardViews ArithmeticCountedModelBounds ArithmeticTermNodesProgram ArithmeticNormalStepProgram ArithmeticOriginalStepProgram.
Module ArithmeticPullbackPositive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MC:derives G (ArithmeticStandardExtensionSetup.models (ArithmeticPullbackBounds.limit B) U V L E h k))
 (MX:derives G (ArithmeticNormalStepProgram.model B N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model (ArithmeticPullbackBounds.limit B) V (Succ (ArithmeticPullbackBounds.limit B)) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model (ArithmeticPullbackBounds.limit B) U (Succ (ArithmeticPullbackBounds.limit B)) Z))
 (HS:derives G (fact R (Succ B) Scope [n;u]))
 (HF:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [n;u;v]))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) (f 22) u z))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n t j u)) :
 derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 apply ArithmeticPullbackSyntax.from_positive.
 eapply ArithmeticPositivePullback.transport;
 [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|apply ArithmeticPullbackBounds.source_limit|exact MX|exact MY|exact MZ|exact HS|exact HF| |exact HP].
 exact (ArithmeticPullbackExport.nodes G B R N H S f g (ArithmeticPullbackBounds.limit B) U V L E h k u z MB MC (ArithmeticPullbackBounds.seed_limit G B) HZ).
Defined.
Definition node G q B R N H S f g K D Q U V L E h k X Y Z n t j v z x y a b h0 i l
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MC:derives G (ArithmeticStandardExtensionSetup.models (ArithmeticPullbackBounds.limit B) U V L E h k))
 (MX:derives G (ArithmeticNormalStepProgram.model B N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model (ArithmeticPullbackBounds.limit B) V (Succ (ArithmeticPullbackBounds.limit B)) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model (ArithmeticPullbackBounds.limit B) U (Succ (ArithmeticPullbackBounds.limit B)) Z))
 (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) x y]))
 (HF:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [n;binary (tag q) x y;v]))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) (f 22) (binary (tag q) x y) z))
 (HT:derives G (ArithmeticStandardProgram.fact B S n t j (binary (tag q) x y)))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t j x y a b h0 i l))
 (HH:derives G (Le (Succ Zero) h0)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) v z j).
Proof.
 eapply transport;[exact MB|exact MP|exact MC|exact MX|exact MY|exact MZ|exact HS|exact HF|exact HZ|].
 exact (ArithmeticStandardPositiveFront.node G q B R (Succ B) N H S K D Q n t j x y a b h0 i l MP HT HV HH).
Defined.

End ArithmeticPullbackPositive.
