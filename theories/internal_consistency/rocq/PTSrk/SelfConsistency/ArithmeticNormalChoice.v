(** Internal Normal-or-Step selection for every literal scoped source, by bounded source-code induction. The premises are nine genuine finite models with fixed elementary capacities; no normalization, step-totality or native coverage premise occurs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax ArithmeticNormalChoiceCases ArithmeticHornCases ArithmeticHornProofs.
Module ArithmeticNormalChoice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalChoiceModels.ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax.ArithmeticNormalChoiceSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs.
Definition point_step G B R A O H K D U N Q t n (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (property B R N Q) t)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (result B N Q n t).
Proof.
 eapply checker;[|exact (original G B R A O H K D U N Q HM)|eapply and_left;exact HS|eapply and_right;exact HS].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G B R (Succ B) (invoke Scope [n;t]) (result B N Q n t)).
 split;[exact (ArithmeticNormalChoiceCases.leaf_branch G false B R A O H K D U N Q n t HM HS)|].
 split;[exact (ArithmeticNormalChoiceCases.leaf_branch G true B R A O H K D U N Q n t HM HS)|].
 split;[exact (ArithmeticNormalChoiceCases.node_branch G PiNode B R A O H K D U N Q n t HM HP HS)|].
 split;[exact (ArithmeticNormalChoiceCases.node_branch G LamNode B R A O H K D U N Q n t HM HP HS)|].
 split;[exact (ArithmeticNormalChoiceCases.node_branch G AppNode B R A O H K D U N Q n t HM HP HS)|exact tt].
Defined.
Definition at_step G B R A O H K D U N Q t (HM:derives G (models B R A O H K D U N Q)) (HP:derives G (before (property B R N Q) t)) : derives G (at_code B R N Q t).
Proof.
 pose proof (push 1 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (point_step _ (up 1 B) (up 1 R) (up 1 A) (up 1 O) (up 1 H) (up 1 K) (up 1 D) (up 1 U) (up 1 N) (up 1 Q) (up 1 t) (Var 0));[apply under;exact PM|apply under;exact PP|apply here].
Defined.
Definition all_selected G B R A O H K D U N Q (HM:derives G (models B R A O H K D U N Q)) : derives G (All (property B R N Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term A) (shift_term O) (shift_term H) (shift_term K) (shift_term D) (shift_term U) (shift_term N) (shift_term Q) (Var 0));[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property B R N Q)) end;apply here.
Defined.
Definition select G B R A O H K D U N Q n t (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (result B N Q n t).
Proof. pose proof (all_elim G _ t (all_selected G B R A O H K D U N Q HM)) as HZ;rewrite property_inst in HZ;exact (use_at G B R N Q t n HZ HS). Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 12 (Imp (models (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Imp (fact (Var 10) (Succ (Var 11)) Scope [Var 1;Var 0]) (result (Var 11) (Var 3) (Var 2) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;do 2 apply imp_intro;eapply (select _ (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under,here|apply here]. Defined.

End ArithmeticNormalChoice.
