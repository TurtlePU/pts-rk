(** Complete beta pullback when both original head prefixes are zero. Literal views identify the source redex, both counting inversions derive the body-to-whole size bound, and the existing beta constructor supplies the actual source step and counted continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticPullbackSyntax ArithmeticPullbackBounds ArithmeticPullbackBetaValue ArithmeticPullbackBudget ArithmeticStandardBetaViewInput ArithmeticStandardExtensionSetup ArithmeticStandardContractSyntax ArithmeticConstructedContractInput ArithmeticConstructedContractValues ArithmeticStandardViews ArithmeticHeadPathZero ArithmeticBetaPrefix ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticAfterStepBeta.
Module ArithmeticPullbackBetaZero.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition with_count G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i))
 (HE:derives G (Eq hf Zero))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b]))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) (f 22) c z))
 (HB:derives G (Le z p)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticPullbackNodeInput.root G AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l HI) as HR.
 pose proof (ArithmeticPullbackNodeInput.view G AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l HI) as HO.
 assert (CI:derives G (ArithmeticConstructedContractInput.inputs B R N H S n t e A c v b)).
 { unfold ArithmeticConstructedContractInput.inputs.
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|].
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.normal G B R N H S f g MB)|].
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.head G B R N H S f g MB)|].
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB)|].
   apply and_intro;[exact (ArithmeticPullbackInput.scope G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HR)|].
   apply and_intro;[exact (ArithmeticPullbackInput.source G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HR)|exact HS]. }
 assert (BI:derives G (ArithmeticStandardContractSyntax.inputs B R S f n t e A c v b z)).
 { unfold ArithmeticStandardContractSyntax.inputs;apply and_intro;[exact (ArithmeticPullbackInput.scope G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HR)|].
   apply and_intro;[exact (ArithmeticPullbackInput.source G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HR)|apply and_intro;[|exact HZ]].
   exact (ArithmeticConstructedContractValues.substitution G B R N H S n t e A c v b f g CI (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB) (ArithmeticStandardExtensionSetup.extension G B R N H S f g MB)). }
 pose proof (ArithmeticStandardBetaViewInput.prepare G B R N H S f g n t e A c v b z funterm arg h0 jf l ann body hf d i MB BI HO HF) as BA.
 assert (EF:derives G (Eq funterm (binary TLam ann body))).
 { eapply ArithmeticHeadPathZero.identity;[exact (ArithmeticStandardExtensionSetup.head G B R N H S f g MB)|].
   eapply ArithmeticFactTransport.transport with (xs:=[n;funterm;hf;binary TLam ann body]);[split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]]|].
   eapply and_right;eapply and_right;eapply and_right;exact HF. }
 assert (ET:derives G (Eq t (ArithmeticBetaPrefix.redex ann body arg))).
 { eapply transitivity;[exact (ArithmeticPullbackNodeInput.start_equal G AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l N (ArithmeticStandardExtensionSetup.head G B R N H S f g MB) HI)|apply binary_equal;[exact EF|apply eq_reflexivity]]. }
 eapply ArithmeticPullbackSyntax.equal_t;[apply symmetry;exact ET|].
 eapply (ArithmeticPullbackBetaValue.fixed G B R N H S f g (ArithmeticPullbackBounds.limit B) U V L E h k Y n t funterm ann body arg c v h0 hf i l z b (ArithmeticBetaPrefix.redex A c v) p e);
 [exact MB|exact (large G B R N H S f g K D Q U V L E h k X Y Z HM)|apply ArithmeticPullbackBounds.seed_limit|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact BA|exact HB|].
 exact (ArithmeticPullbackBudget.beta_count G h0 hf d i l jf e (and_left _ _ _ HO) (and_left _ _ _ HF)).
Defined.
Definition with_counts G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i zl zv za z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i))
 (HE:derives G (Eq hf Zero))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b]))
 (HA:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) p (binary TLam A c) v zl zv))
 (HL:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) zl A c za z)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 eapply (with_count G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i z);[exact HM|exact HI|exact HF|exact HE|exact HS|eapply and_right;eapply and_right;exact HL|].
 eapply transitive;[exact (ArithmeticAfterStepBeta.second G (ArithmeticCountedModelBounds.nodes B) (f 22) zl A c za z HL)|exact (ArithmeticAfterStepBeta.first G (ArithmeticCountedModelBounds.nodes B) (f 22) p (binary TLam A c) v zl zv HA)].
Defined.
Definition with_outer G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i zl zv
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i))
 (HE:derives G (Eq hf Zero))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b]))
 (HA:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) p (binary TLam A c) v zl zv)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticTermNodesViews.node_view G LamNode (ArithmeticCountedModelBounds.nodes B) (f 22) A c zl (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB)) (and_left _ _ _ (and_right _ _ _ HA))) as HV.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HF) as PHF;unfold raise in PHF;rewrite ArithmeticStandardViews.point_rename in PHF;cbn [rename_formula rename_term map] in PHF.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula rename_term map] in PHE.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HA) as PHA;unfold raise in PHA;rewrite ArithmeticTermNodesViews.point_rename,ArithmeticCountedModelBounds.nodes_rename,binary_rename in PHA;cbn [rename_formula rename_term map] in PHA.

 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (with_counts _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 A) (up 2 c) (up 2 v) (up 2 b) (up 2 p) (up 2 funterm) (up 2 arg) (up 2 h0) (up 2 jf) (up 2 l) (up 2 ann) (up 2 body) (up 2 hf) (up 2 d) (up 2 i) (up 2 zl) (up 2 zv) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHF|apply under;exact PHE|apply under;exact PHS|apply under;exact PHA|].
 unfold up;rewrite <-ArithmeticCountedModelBounds.nodes_rename;apply here.
Defined.
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i))
 (HE:derives G (Eq hf Zero))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b])) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticPullbackNodeInput.root G AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l HI) as HR.
 pose proof (ArithmeticTermNodesViews.node_view G AppNode (ArithmeticCountedModelBounds.nodes B) (f 22) (binary TLam A c) v p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB)) (ArithmeticPullbackInput.size G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HR)) as HV.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HF) as PHF;unfold raise in PHF;rewrite ArithmeticStandardViews.point_rename in PHF;cbn [rename_formula rename_term map] in PHF.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula rename_term map] in PHE.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_formula rename_term map] in PHS.

 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (with_outer _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 A) (up 2 c) (up 2 v) (up 2 b) (up 2 p) (up 2 funterm) (up 2 arg) (up 2 h0) (up 2 jf) (up 2 l) (up 2 ann) (up 2 body) (up 2 hf) (up 2 d) (up 2 i) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHF|apply under;exact PHE|apply under;exact PHS|].
 unfold up;rewrite <-ArithmeticCountedModelBounds.nodes_rename,<-binary_rename;apply here.
Defined.

End ArithmeticPullbackBetaZero.
