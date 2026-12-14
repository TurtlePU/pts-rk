(** Rebuild one zero-head annotated node after a normal step in either child. The same interface derives the exact count decrement, output envelope, both literal query bounds and actual Standard continuation for all six congruences. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgram ArithmeticNormalStepProgram ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticStandardProgressNodeSyntax ArithmeticStandardProgressGuards ArithmeticStandardProgressBounds ArithmeticStandardProgressHead ArithmeticStandardAtomicSource ArithmeticStandardConstructors ArithmeticHeadPathProgram ArithmeticNormalStepConstructors ArithmeticStandardCongruenceSyntax.
Module ArithmeticStandardProgressJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressSyntax.ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup ArithmeticStandardProgressNodeSyntax.ArithmeticStandardProgressNodeSyntax.

Definition rebuild G q B R m N H S K D Q n x y a b i j
 (HM:derives G (models B R m N H S K D Q))
 (HN:derives G (Le n B)) (HU:derives G (Le (binary (tag q) x y) B))
 (HC:derives G (Le (Add Zero (Add i j)) B))
 (HO:derives G (ArithmeticStandardProgressBounds.output B n (binary (tag q) x y) (binary (tag q) a b)))
 (HA:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n a i x))
 (HB:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D (next q n) b j y)) :
 derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n (binary (tag q) a b) (Add Zero (Add i j)) (binary (tag q) x y)).
Proof.
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (new_standard G B R m N H S K D Q HM)|exact HA|exact HB| |].
 - apply ArithmeticHeadPathProgram.identity with (T:=N) (m:=Succ B);[exact (new_head G B R m N H S K D Q HM)|].
   eapply ArithmeticStandardProgressBounds.identity_bound;[exact HN|exact HU|exact HO].
 - eapply ArithmeticStandardProgressBounds.standard_bound;[exact HN|exact HU|exact HC|exact HO].
Defined.
Definition normal_lift G q side B N Q n a b s
 (HM:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.Step
  [ArithmeticStandardCongruenceSyntax.child_context q side n;ArithmeticStandardCongruenceSyntax.child side a b;s]))
 (HG:derives G (guard q side B N Q n a))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b s]) (ArithmeticStandardProgressBounds.limit B))) :
 derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b s]).
Proof. destruct side;[eapply ArithmeticNormalStepConstructors.left|eapply ArithmeticNormalStepConstructors.right];[exact HM|exact HS|exact HG|exact HB|exact HM|exact HS|exact HG|exact HB]. Defined.
Definition join_point G q side B R m N H S K D Q n t e x y a b h i j s k
 (HM:derives G (models B R m N H S K D Q))
 (HI:derives G (inputs q B N H S n t e x y a b h i j))
 (HG:derives G (guard q side B N Q n a))
 (HP:derives G (step_point B D Q (ArithmeticStandardCongruenceSyntax.child_context q side n)
  (ArithmeticStandardCongruenceSyntax.child side a b) (ArithmeticStandardCongruenceSyntax.child_count side i j)
  (ArithmeticStandardCongruenceSyntax.child side x y) s k)) :
 derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (standard G q B N H S n t e x y a b h i j HI) as HF.
 pose proof (first G q B N H S n t e x y a b h i j HI) as HA.
 pose proof (second G q B N H S n t e x y a b h i j HI) as HB.
 pose proof (field G B S n t e (binary (tag q) x y) 0 HF) as BN.
 pose proof (field G B S n t e (binary (tag q) x y) 3 HF) as BU.
 pose proof (and_left _ _ _ HP) as EK.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as EN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as ES.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as ED.
 pose proof (decrement G side e h i j k (count G q B N H S n t e x y a b h i j HI) (zero_head G q B N H S n t e x y a b h i j HI) EK) as EC.
 pose proof (ArithmeticStandardProgressHead.tail_bound G B e (ArithmeticStandardCongruenceSyntax.count side Zero i j k) EC (field G B S n t e (binary (tag q) x y) 2 HF)) as BC.
 assert (BO:derives G (ArithmeticStandardProgressBounds.output B n (binary (tag q) x y) (ArithmeticStandardCongruenceSyntax.output q side a b s))).
 { destruct side;apply ArithmeticStandardProgressBounds.node.
   - exact EN.
   - apply ArithmeticStandardProgressBounds.original;exact (field G B S (next q n) b j y 1 HB).
   - apply ArithmeticStandardProgressBounds.original;exact (field G B S n a i x 1 HA).
   - exact EN. }
 assert (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b s])).
 { eapply normal_lift;[exact (normal_step G B R m N H S K D Q HM)|exact ES|exact HG|].
   eapply ArithmeticStandardProgressBounds.step_bound;[exact BN| |exact BU|exact BO].
   exact (ArithmeticStandardAtomicSource.head_field G B H n t h (binary (tag q) a b) 3 (prefix G q B N H S n t e x y a b h i j HI)). }
 assert (HC:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n (ArithmeticStandardCongruenceSyntax.output q side a b s) (ArithmeticStandardCongruenceSyntax.count side Zero i j k) (binary (tag q) x y))).
 { destruct side.
   - eapply rebuild;[exact HM|exact BN|exact BU|exact BC|exact BO|exact ED|eapply standard_export;[exact HM|exact HB]].
   - eapply rebuild;[exact HM|exact BN|exact BU|exact BC|exact BO|eapply standard_export;[exact HM|exact HA]|exact ED]. }
 apply or_right;eapply introduce;[exact BN|exact (field G B S n t e (binary (tag q) x y) 2 HF)|exact BU|].
 unfold step_point;apply and_intro;[exact EC|apply and_intro;[exact BO|apply and_intro;[|exact HC]]].
 eapply ArithmeticFactTransport.transport;[|exact HS]. split;[apply eq_reflexivity|split;[apply symmetry;exact (start_equal G q B N H S n t e x y a b h i j HI)|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition positive G q side B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q))
 (HI:derives G (inputs q B N H S n t e x y a b h i j))
 (HG:derives G (guard q side B N Q n a))
 (HP:derives G (recursive q side B D Q n a b i j x y)) : derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HG) as PG;unfold raise in PG;rewrite guard_rename in PG.
 unfold recursive,ArithmeticStandardProgressSyntax.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename,binary_rename.
 eapply (join_point _ q side);[apply under;exact PM|apply under;exact PI|apply under;exact PG|].
 match goal with |-derives (?A::?GG) _=>pose proof (here GG A) as HH end.
 unfold up in HH;rewrite ArithmeticStandardCongruenceSyntax.child_context_rename,!ArithmeticStandardCongruenceSyntax.child_rename,?ArithmeticStandardCongruenceSyntax.child_count_rename in HH.
 unfold up;rewrite ArithmeticStandardCongruenceSyntax.child_context_rename,!ArithmeticStandardCongruenceSyntax.child_rename,?ArithmeticStandardCongruenceSyntax.child_count_rename;exact HH.
Defined.

End ArithmeticStandardProgressJoin.
