(** Shared zero-prefix child reconstruction. Source and target scope/code bounds, the parent envelope and exact structural budget are derived from the original certificates. One proof covers all six annotated child positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackNodeInput ArithmeticPullbackInput ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPullbackJoin ArithmeticPullbackAfter ArithmeticPullbackExport ArithmeticPullbackBudget ArithmeticNormalStepProgram ArithmeticStandardProgram ArithmeticStandardExtensionBounds ArithmeticStandardExtensionSetup ArithmeticCountedModelBounds ArithmeticStandardExtensionBudget ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackRebuild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticPullbackNodeInput.ArithmeticPullbackNodeInput ArithmeticStandardCongruenceSyntax.ArithmeticStandardCongruenceSyntax.

Definition parent_positive G p za zb (HE:derives G (Eq p (Succ (Add za zb)))) : derives G (Le (Succ Zero) p).
Proof. eapply right_equality;[apply symmetry;exact HE|apply successor_monotone,ArithmeticOrderDeductions.zero]. Defined.
Definition child_le G side p za zb (HE:derives G (Eq p (Succ (Add za zb)))) : derives G (Le (child_count side za zb) p).
Proof. eapply right_equality;[apply symmetry;exact HE|apply successor_right;destruct side;[apply extend_right|apply ArithmeticDigitBounds.extend_left]]. Defined.
Definition value G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb s r
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j))
 (HC:derives G (Eq p (Succ (Add za zb))))
 (HG:derives G (ArithmeticPullbackJoin.guard q side (ArithmeticPullbackBounds.limit B) V Y n a))
 (HO:derives G (ArithmeticPullbackBounds.output B (child_context q side n) (child side x y) s))
 (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Y ArithmeticNormalStepProgram.Step [child_context q side n;child side a b;s]))
 (HB:derives G (Le r (ArithmeticStandardExtensionBudget.one_step (child_count side za zb) (child_count side i j))))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard (ArithmeticPullbackBounds.limit B)) (k 6) (child_context q side n) s r v)) :
 derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.
 pose proof (ArithmeticPullbackNodeInput.root G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j HI) as HR.
 pose proof (ArithmeticPullbackNodeInput.first G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j HI) as HA.
 pose proof (ArithmeticPullbackNodeInput.second G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j HI) as HD.
 pose proof (ArithmeticPullbackNodeInput.start_equal G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j N (ArithmeticStandardExtensionSetup.head G B R N H S f g MB) HI) as ET.
 assert (BT:derives G (Le (binary (tag q) a b) B)).
 { eapply left_equality;[exact ET|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p 1 HR)]. }
 assert (BZ:derives G (Le p (ArithmeticCountedModelBounds.nodes (ArithmeticPullbackBounds.limit B)))).
 { eapply transitive;[exact (ArithmeticPullbackInput.size_field G B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p 1 HR)|apply ArithmeticPullbackExport.nodes_bound,ArithmeticPullbackBounds.seed_limit]. }
 pose proof (ArithmeticPullbackAfter.final_standard G B R N H S f g K D Q U V L E h k X Y Z n a i x HM HA) as EA.
 pose proof (ArithmeticPullbackAfter.final_standard G B R N H S f g K D Q U V L E h k X Y Z (next q n) b j y HM HD) as ED.
 assert (EO:derives G (ArithmeticPullbackBounds.output B n (binary (tag q) x y) (output q side a b s))).
 { destruct side;apply ArithmeticPullbackBounds.node.
   - exact HO.
   - apply ArithmeticPullbackBounds.original;apply reflects;exact (field_bound G S (Succ B) Context [next q n;b;j;y] 1 HD).
   - apply ArithmeticPullbackBounds.original;apply reflects;exact (field_bound G S (Succ B) Context [n;a;i;x] 1 HA).
   - exact HO. }
 eapply ArithmeticPullbackSyntax.equal_t;[apply symmetry;exact ET|].
 destruct side.
 - eapply (ArithmeticPullbackJoin.value _ q true B U V L E h k Y n a b (binary (tag q) x y) v y s r j p e);
   [exact MC|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q true x y v) p 0 HR)|exact BT|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q true x y v) p 3 HR)|exact (ArithmeticPullbackInput.step_field G B R S X (f 22) n t e (binary (tag q) x y) (output q true x y v) p 2 HR)|exact BZ|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q true x y v) p 2 HR)| |exact EO|exact HS|exact HG|exact HF|exact ED].
   eapply ArithmeticPullbackBudget.node_left;[exact (parent_positive G p za zb HC)|exact (child_le G true p za zb HC)|exact HB|apply reflexive|exact (ArithmeticPullbackNodeInput.count_zero G q B R H S X (f 22) n t e x y (output q true x y v) p a b h0 i j HI)].
 - eapply (ArithmeticPullbackJoin.value _ q false B U V L E h k Y n a b (binary (tag q) x y) x v s i r p e);
   [exact MC|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q false x y v) p 0 HR)|exact BT|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q false x y v) p 3 HR)|exact (ArithmeticPullbackInput.step_field G B R S X (f 22) n t e (binary (tag q) x y) (output q false x y v) p 2 HR)|exact BZ|exact (ArithmeticPullbackInput.field G B R S X (f 22) n t e (binary (tag q) x y) (output q false x y v) p 2 HR)| |exact EO|exact HS|exact HG|exact EA|exact HF].
   eapply ArithmeticPullbackBudget.node_right;[exact (parent_positive G p za zb HC)|exact (child_le G false p za zb HC)|apply reflexive|exact HB|exact (ArithmeticPullbackNodeInput.count_zero G q B R H S X (f 22) n t e x y (output q false x y v) p a b h0 i j HI)].
Defined.

End ArithmeticPullbackRebuild.
