(** Lift first-child progress to the whole zero-prefix source without requiring a normal target. This shares exact decrement, envelope and reconstruction lemmas and enables the positive-function beta branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticStandardProgressSetup ArithmeticStandardProgressSyntax ArithmeticStandardProgressBounds ArithmeticStandardProgressHead ArithmeticStandardProgressJoin ArithmeticStandardProgressNodeSyntax ArithmeticStandardExtensionSetup ArithmeticNormalStepProgram ArithmeticStandardProgram.
Module ArithmeticPullbackFirstProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition with_point G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j s r
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y v p a b h0 i j))
 (HG:derives G (ArithmeticNormalStepProgram.left_guard q (ArithmeticStandardProgressBounds.limit B) Q a))
 (HP:derives G (ArithmeticStandardProgressSyntax.step_point B D Q n a i x s r)) : derives G (ArithmeticStandardProgressSyntax.positive B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (ArithmeticPullbackNodeInput.root G q B R H S X (f 22) n t e x y v p a b h0 i j HI) as HR.
 pose proof (ArithmeticPullbackNodeInput.second G q B R H S X (f 22) n t e x y v p a b h0 i j HI) as HD.
 pose proof (ArithmeticPullbackNodeInput.start_equal G q B R H S X (f 22) n t e x y v p a b h0 i j N (ArithmeticStandardExtensionSetup.head G B R N H S f g MB) HI) as ET.
 pose proof (and_left _ _ _ HP) as ER.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as EO.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as ES.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as ED.
 pose proof (ArithmeticStandardProgressNodeSyntax.decrement G true e h0 i j r (ArithmeticPullbackNodeInput.count G q B R H S X (f 22) n t e x y v p a b h0 i j HI) (ArithmeticPullbackNodeInput.zero G q B R H S X (f 22) n t e x y v p a b h0 i j HI) ER) as EC.
 pose proof (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) v p 0 HR) as BN.
 pose proof (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) v p 2 HR) as BE.
 pose proof (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) v p 3 HR) as BU.
 assert (BT:derives G (Le (binary (tag q) a b) B)) by (eapply left_equality;[exact ET|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) v p 1 HR)]).
 pose proof (ArithmeticStandardProgressHead.tail_bound G B e (Add Zero (Add r j)) EC BE) as BC.
 assert (BO:derives G (ArithmeticStandardProgressBounds.output B n (binary (tag q) x y) (binary (tag q) s b))).
 { apply ArithmeticStandardProgressBounds.node;[exact EO|apply ArithmeticStandardProgressBounds.original;apply reflects;exact (field_bound G S (Succ B) Context [next q n;b;j;y] 1 HD)]. }
 eapply ArithmeticStandardProgressSyntax.introduce;[exact BN|exact BE|exact BU|].
 unfold ArithmeticStandardProgressSyntax.step_point;apply and_intro;[exact EC|apply and_intro;[exact BO|apply and_intro]].
 - eapply ArithmeticFactTransport.transport with (xs:=[n;binary (tag q) a b;binary (tag q) s b]);[split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]|].
   eapply (ArithmeticStandardProgressJoin.normal_lift _ q true);
   [exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact ES|exact HG|exact (ArithmeticStandardProgressBounds.step_bound G B n (binary (tag q) a b) (binary (tag q) x y) (binary (tag q) s b) BN BT BU BO)].
 - eapply ArithmeticStandardProgressJoin.rebuild;[exact MP|exact BN|exact BU|exact BC|exact BO|exact ED|].
   exact (ArithmeticStandardProgressSetup.standard_export G B R (Succ B) N H S K D Q (next q n) b j y MP HD).
Defined.
Definition transport G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y v p a b h0 i j))
 (HG:derives G (ArithmeticNormalStepProgram.left_guard q (ArithmeticStandardProgressBounds.limit B) Q a))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n a i x)) : derives G (ArithmeticStandardProgressSyntax.positive B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename in PHI.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HG) as PHG;unfold raise in PHG;rewrite ArithmeticNormalStepProgram.left_guard_rename,ArithmeticStandardProgressBounds.limit_rename in PHG.
 unfold ArithmeticStandardProgressSyntax.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite ArithmeticStandardProgressSyntax.positive_rename,binary_rename.
 eapply (with_point _ q (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 x) (up 2 y) (up 2 v) (up 2 p) (up 2 a) (up 2 b) (up 2 h0) (up 2 i) (up 2 j) (Var 1) (Var 0));[apply under;exact PHM|apply under;exact PHI|apply under;exact PHG|apply here].
Defined.

End ArithmeticPullbackFirstProgress.
