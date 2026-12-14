(** Use the two strictly smaller scoped children to select annotated binder and non-lambda application steps. The literal left and right guards are derived from the actual function constructor and normality, preserving normal-order priority. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceCore ArithmeticNormalChoiceSyntax ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels ArithmeticNormalAtomicView ArithmeticNormalConstructors ArithmeticNormalStepConstructors ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackNodeCases ArithmeticReadbackImageSyntax ArithmeticScopeViews.
Module ArithmeticNormalChoiceNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels.ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax.ArithmeticNormalChoiceSyntax ArithmeticNormalChoiceCore.ArithmeticNormalChoiceCore ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition guarded G q B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HG:derives G (ArithmeticNormalStepProgram.left_guard q (limit B) Q a)) (HN:derives G (Imp (ArithmeticNormalizedFacts.fact N (Succ (limit B)) ArithmeticNormalizedProgram.Normal [n;a]) (ArithmeticNormalizedFacts.fact N (Succ (limit B)) (normal_op (first_normal q)) [n;a]))) (HA:derives G (result B N Q n a)) (HB:derives G (result B N Q (next q n) b)) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 eapply or_elim;[exact HA| |].
 - eapply or_elim;[apply under;exact HB| |].
   + eapply node_normal;[do 2 apply under;exact HM|do 2 apply under;exact HS|eapply imp_elim;[do 2 apply under;exact HN|apply under,here]|apply here].
   + eapply right_positive;[do 2 apply under;exact HM|do 2 apply under;exact HS|eapply imp_elim;[do 2 apply under;exact HN|apply under,here]|apply here].
 - eapply left_positive;[apply under;exact HM|apply under;exact HS|apply under;exact HG|apply here].
Defined.
Definition binder G q (HQ:q<>AppNode) B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (ArithmeticNormalChoiceSyntax.property B R N Q) (binary (tag q) a b))) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q B R n a b (original G B R A O H K D U N Q HM) HS) as HC.
 eapply guarded;[exact HM|exact HS| | | |].
 - destruct q;[apply eq_reflexivity|apply eq_reflexivity|exfalso;apply HQ;reflexivity].
 - destruct q;[apply identity|apply identity|exfalso;apply HQ;reflexivity].
 - eapply use_at;[eapply prior_value;[exact HP|apply first_bound]|eapply and_left;exact HC].
 - eapply use_at;[eapply prior_value;[exact HP|apply second_bound]|eapply and_right;exact HC].
Defined.
Definition nonlambda G tag (HD:tag<>TLam) B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (ArithmeticNormalChoiceSyntax.property B R N Q) (binary TApp (unary tag a) b))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp (unary tag a) b])) (HG:derives G (ArithmeticNormalStepProgram.fact (limit B) Q ArithmeticNormalStepProgram.NonLambda [unary tag a])) : derives G (result B N Q n (binary TApp (unary tag a) b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G AppNode B R n (unary tag a) b (original G B R A O H K D U N Q HM) HS) as HC.
 eapply (guarded G AppNode B R A O H K D U N Q n (unary tag a) b);[exact HM|exact HS|exact HG| | |].
 - apply imp_intro;eapply ArithmeticNormalAtomicView.normal_atomic;[exact HD|apply under;exact (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM)|apply here].
 - eapply use_at;[eapply prior_value;[exact HP|apply first_bound]|eapply and_left;exact HC].
 - eapply use_at;[eapply prior_value;[exact HP|apply second_bound]|eapply and_right;exact HC].
Defined.
Definition leaf_function G variable B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (ArithmeticNormalChoiceSyntax.property B R N Q) (binary TApp (unary (ArithmeticNormalConstructors.leaf_tag variable) a) b))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp (unary (ArithmeticNormalConstructors.leaf_tag variable) a) b])) : derives G (result B N Q n (binary TApp (unary (ArithmeticNormalConstructors.leaf_tag variable) a) b)).
Proof.
 eapply nonlambda;[destruct variable;discriminate|exact HM|exact HP|exact HS|].
 eapply ArithmeticNormalStepConstructors.leaf;[exact (step G B R A O H K D U N Q HM)|].
 apply ArithmeticNormalChoiceBounds.nonlambda;eapply transitive;[apply forget_successor,first_bound|exact (scope_t G B R n _ HS)].
Defined.
Definition node_function G application B R A O H K D U N Q n a b c (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (ArithmeticNormalChoiceSyntax.property B R N Q) (binary TApp (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b) c))) (HS:derives G (fact R (Succ B) Scope [n;binary TApp (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b) c])) : derives G (result B N Q n (binary TApp (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b) c)).
Proof.
 eapply nonlambda;[destruct application;discriminate|exact HM|exact HP|exact HS|].
 eapply ArithmeticNormalStepConstructors.node;[exact (step G B R A O H K D U N Q HM)|].
 apply ArithmeticNormalChoiceBounds.nonlambda;eapply transitive;[apply forget_successor,first_bound|exact (scope_t G B R n _ HS)].
Defined.

End ArithmeticNormalChoiceNodes.
