(** Inspect the actual scoped function constructor. Lambda functions contract before either child; every other original constructor derives the non-lambda guard and uses the child selection deductions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax ArithmeticNormalChoiceCore ArithmeticNormalChoiceNodes ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticScopeViews ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments.
Module ArithmeticNormalChoiceApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels.ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax.ArithmeticNormalChoiceSyntax ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition leaf_branch G variable B R A O H K D U N Q n f v (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (property B R N Q) (binary TApp f v))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp f v])) : branch (leaf_clause variable) G B R (Succ B) (invoke Scope [n;f]) (result B N Q n (binary TApp f v)).
Proof.
 pose proof (push 3 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM;rewrite ?binary_rename in PHM.
 pose proof (push 3 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (push 3 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?binary_rename in PHS.
 unfold branch;rewrite leaf_size;unfold raise;rewrite result_rename,binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_clause variable) R (Succ B) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;f] 1 (leaf_head variable) (here _ _)) as EF end.
 rewrite leaf_size in EF;cbn [nth] in EF.
 match goal with |-derives ?C _=>assert (ER:derives C (Eq (binary TApp (unary (leaf_tag variable) (Var 1)) (up 3 v)) (binary TApp (up 3 f) (up 3 v)))) by (apply binary_equal;[exact EF|apply eq_reflexivity]);
 assert (HSC:derives C (fact (up 3 R) (Succ (up 3 B)) Scope [up 3 n;binary TApp (unary (leaf_tag variable) (Var 1)) (up 3 v)])) by (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact ER|apply under;exact PHS]);
 assert (HPC:derives C (before (property (up 3 B) (up 3 R) (up 3 N) (up 3 Q)) (binary TApp (unary (leaf_tag variable) (Var 1)) (up 3 v)))) by (eapply ArithmeticPrefixRules.restrict;[apply under;exact PHP|eapply right_equality;[exact ER|apply reflexive]]) end.
 eapply equal_t;[exact ER|].
 eapply (ArithmeticNormalChoiceNodes.leaf_function _ variable (up 3 B) (up 3 R) (up 3 A) (up 3 O) (up 3 H) (up 3 K) (up 3 D) (up 3 U) (up 3 N) (up 3 Q) (up 3 n) (Var 1) (up 3 v));[apply under;exact PHM|exact HPC|exact HSC].
Defined.
Definition node_branch G q B R A O H K D U N Q n f v (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (property B R N Q) (binary TApp f v))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp f v])) : branch (node_clause q) G B R (Succ B) (invoke Scope [n;f]) (result B N Q n (binary TApp f v)).
Proof.
 pose proof (push 3 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM;rewrite ?binary_rename in PHM.
 pose proof (push 3 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (push 3 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?binary_rename in PHS.
 unfold branch;rewrite node_size;unfold raise;rewrite result_rename,binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_clause q) R (Succ B) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;f] 1 (node_head q) (here _ _)) as EF end.
 rewrite node_size in EF;cbn [nth] in EF.
 match goal with |-derives ?C _=>assert (ER:derives C (Eq (binary TApp (binary (tag q) (Var 1) (Var 2)) (up 3 v)) (binary TApp (up 3 f) (up 3 v)))) by (apply binary_equal;[exact EF|apply eq_reflexivity]);
 assert (HSC:derives C (fact (up 3 R) (Succ (up 3 B)) Scope [up 3 n;binary TApp (binary (tag q) (Var 1) (Var 2)) (up 3 v)])) by (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact ER|apply under;exact PHS]);
 assert (HPC:derives C (before (property (up 3 B) (up 3 R) (up 3 N) (up 3 Q)) (binary TApp (binary (tag q) (Var 1) (Var 2)) (up 3 v)))) by (eapply ArithmeticPrefixRules.restrict;[apply under;exact PHP|eapply right_equality;[exact ER|apply reflexive]]) end.
 eapply equal_t;[exact ER|].
 destruct q.
 - eapply (ArithmeticNormalChoiceNodes.node_function _ false (up 3 B) (up 3 R) (up 3 A) (up 3 O) (up 3 H) (up 3 K) (up 3 D) (up 3 U) (up 3 N) (up 3 Q) (up 3 n) (Var 1) (Var 2) (up 3 v));[apply under;exact PHM|exact HPC|exact HSC].
 - eapply (ArithmeticNormalChoiceCore.beta _ (up 3 B) (up 3 R) (up 3 A) (up 3 O) (up 3 H) (up 3 K) (up 3 D) (up 3 U) (up 3 N) (up 3 Q) (up 3 n) (Var 1) (Var 2) (up 3 v));[apply under;exact PHM|exact HSC].
 - eapply (ArithmeticNormalChoiceNodes.node_function _ true (up 3 B) (up 3 R) (up 3 A) (up 3 O) (up 3 H) (up 3 K) (up 3 D) (up 3 U) (up 3 N) (up 3 Q) (up 3 n) (Var 1) (Var 2) (up 3 v));[apply under;exact PHM|exact HPC|exact HSC].
Defined.
Definition application G B R A O H K D U N Q n f v (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (property B R N Q) (binary TApp f v))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp f v])) : derives G (result B N Q n (binary TApp f v)).
Proof.
 pose proof (and_left _ _ _ (ArithmeticScopeViews.node_children G AppNode B R n f v (original G B R A O H K D U N Q HM) HS)) as HF.
 eapply checker;[|exact (original G B R A O H K D U N Q HM)|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G B R (Succ B) (invoke Scope [n;f]) (result B N Q n (binary TApp f v))).
 split;[exact (leaf_branch G false B R A O H K D U N Q n f v HM HP HS)|].
 split;[exact (leaf_branch G true B R A O H K D U N Q n f v HM HP HS)|].
 split;[exact (node_branch G PiNode B R A O H K D U N Q n f v HM HP HS)|].
 split;[exact (node_branch G LamNode B R A O H K D U N Q n f v HM HP HS)|].
 split;[exact (node_branch G AppNode B R A O H K D U N Q n f v HM HP HS)|exact tt].
Defined.

End ArithmeticNormalChoiceApplication.
