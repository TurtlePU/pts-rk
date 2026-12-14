(** Combine the two child progress alternatives, derive application guards, and discharge all zero-head constructors by bounded induction on the original normal target code. Positive head prefixes use the already checked exact one-step decrement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticStandardProgressNodeSyntax ArithmeticStandardProgressGuards ArithmeticStandardProgressJoin ArithmeticStandardProgressHead ArithmeticHeadPathFront ArithmeticNormalStepExclusion ArithmeticStandardViews ArithmeticStandardIdentityConstructors.
Module ArithmeticStandardProgressNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressSyntax.ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup ArithmeticStandardProgressNodeSyntax.ArithmeticStandardProgressNodeSyntax.

Definition stopped_node G q B N H S D Q n t e x y a b h i j
 (HI:derives G (inputs q B N H S n t e x y a b h i j))
 (HA:derives G (And (Eq a x) (Eq i Zero))) (HB:derives G (And (Eq b y) (Eq j Zero))) :
 derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 apply stopped.
 - eapply transitivity;[exact (start_equal G q B N H S n t e x y a b h i j HI)|apply binary_equal;[eapply and_left;exact HA|eapply and_left;exact HB]].
 - eapply transitivity;[exact (count G q B N H S n t e x y a b h i j HI)|].
   eapply transitivity;[apply addition;[exact (zero_head G q B N H S n t e x y a b h i j HI)|apply addition;[eapply and_right;exact HA|eapply and_right;exact HB]]|].
   eapply transitivity;[apply left_zero|apply left_zero].
Defined.
Definition combine G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q))
 (HI:derives G (inputs q B N H S n t e x y a b h i j))
 (HA:derives G (result B D Q n a i x))
 (HB:derives G (result B D Q (next q n) b j y)) : derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 eapply or_elim;[exact HA| |].
 - eapply or_elim;[apply under;exact HB| |].
   + eapply stopped_node;[apply under,under;exact HI|apply under,here|apply here].
   + eapply (ArithmeticStandardProgressJoin.positive _ q false);[apply under,under;exact HM|apply under,under;exact HI| |apply here].
     eapply ArithmeticStandardProgressGuards.right_guard;[apply under,under;exact HM|apply under,under;exact HI|eapply and_left;apply under,here].
 - eapply (ArithmeticStandardProgressJoin.positive _ q true);[apply under;exact HM|apply under;exact HI| |apply here].
   eapply ArithmeticStandardProgressGuards.left_guard;[apply under;exact HM|apply under;exact HI].
Defined.
Definition zero_node G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) (binary (tag q) x y)))
 (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticNormalStepExclusion.normal_children G q B R m N n x y (normal G B R m N H S K D Q HM) (normal_target G q B N H S n t e x y a b h i j HI)) as HC.
 eapply combine;[exact HM|exact HI| |].
 - eapply use_at;[eapply prior_value;[exact HP|apply first_bound]|exact (first G q B N H S n t e x y a b h i j HI)|eapply and_left;exact HC].
 - eapply use_at;[eapply prior_value;[exact HP|apply second_bound]|exact (second G q B N H S n t e x y a b h i j HI)|eapply and_right;exact HC].
Defined.
Definition with_view G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) (binary (tag q) x y)))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;binary (tag q) x y]))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h i j)) : derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HV))) as HH.
 eapply or_elim;[exact (ArithmeticHeadPathFront.front G B H N (Succ B) n t h (binary (tag q) a b) (old_head G B R m N H S K D Q HM) HH)| |].
 - eapply zero_node;[apply under;exact HM|apply under;exact HP|].
   unfold inputs;apply and_intro;[apply under;exact HF|apply and_intro;[apply under;exact HN|apply and_intro;[apply under;exact HV|apply here]]].
 - eapply ArithmeticStandardProgressHead.node_positive;[apply under;exact HM|apply under;exact HF|apply under;exact HV|apply here].
Defined.
Definition node G q B R m N H S K D Q n t e x y
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) (binary (tag q) x y)))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;binary (tag q) x y])) : derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticStandardViews.node_view G q B S B H n t e x y (old_standard G B R m N H S K D Q HM) HF) as HV.
 pose proof (push 5 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,binary_rename in PP.
 pose proof (push 5 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename,binary_rename in PF.
 pose proof (push 5 B G _ HN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;cbn [map rename_term] in PN;rewrite binary_rename in PN.
 unfold ArithmeticStandardViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply (with_view _ q (up 5 B) (up 5 R) (up 5 m) (up 5 N) (up 5 H) (up 5 S) (up 5 K) (up 5 D) (up 5 Q) (up 5 n) (up 5 t) (up 5 e) (up 5 x) (up 5 y) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PP|apply under;exact PF|apply under;exact PN|apply here].
Defined.

End ArithmeticStandardProgressNode.
