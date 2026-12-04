(** Choose every typed binder-lift model in an acyclic order. All seeds use only earlier models; no worker success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticHereditaryNormalSetup ArithmeticTypingShiftSetup ArithmeticTypingShiftModelLimits ArithmeticTypedModelSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionLimitActions ArithmeticHereditaryNaturalitySetup ArithmeticTypedLiftSetup ArithmeticTypedReplacementLift ArithmeticTypingShiftCarrier ArithmeticContextLookupModelSyntax.
Module ArithmeticTypedLiftModelLimits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition source_seed P:=(Add (syntax_bound P) (normal_bound P)).
Definition enlarged_seed P Q S:=(Add (syntax_bound Q) (Add (normal_bound Q) (Add (worker_bound Q) (Add (entry_bound Q) (Add (syntax_bound P) (ArithmeticTypingShiftSetup.shift_bound S)))))).
Definition target_seed P V:=(Add (syntax_bound (ArithmeticWorkerConstructionSetup.source V)) (Add (normal_bound (ArithmeticWorkerConstructionSetup.source V)) (Add (syntax_bound P) (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V))))).
Definition new_source_seed S V:=(Add (ArithmeticTypingShiftSetup.out_bound S) (Add (ArithmeticTypingShiftSetup.out_aux_bound S) (Add (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V)) (ArithmeticContextLookupModelSyntax.completion_limit (ArithmeticTypingShiftSetup.context_bound S))))).
Definition new_target_seed T V:=(Add (ArithmeticTypingShiftSetup.out_bound T) (Add (ArithmeticTypingShiftSetup.out_aux_bound T) (Add (ArithmeticWorkerConstructionSetup.destination_bound V) (entry_bound (ArithmeticWorkerConstructionSetup.source V))))).
Definition source_instance P (a:nat->term):=ArithmeticTypingShiftModelLimits.instance (source_seed P) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10).
Definition enlarged_instance P Q (a:nat->term):=ArithmeticTypedModelSyntax.instance (enlarged_seed P Q (source_instance P a)) (a 11) (a 12) (a 13) (a 14).
Definition worker_instance P Q (a:nat->term):=ArithmeticWorkerConstructionLimits.instance (enlarged_instance P Q a) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) (a 27) (a 28) (a 29) (a 30) (a 31) (a 32) (a 33).
Definition target_instance P Q (a:nat->term):=ArithmeticTypingShiftModelLimits.instance (target_seed P (worker_instance P Q a)) (a 34) (a 35) (a 36) (a 37) (a 38) (a 39) (a 40) (a 41) (a 42) (a 43) (a 44).
Definition new_source_instance P Q (a:nat->term):=ArithmeticTypedModelSyntax.instance (new_source_seed (source_instance P a) (worker_instance P Q a)) (a 45) (a 46) (a 47) (a 48).
Definition new_target_instance P Q (a:nat->term):=ArithmeticTypedModelSyntax.instance (new_target_seed (target_instance P Q a) (worker_instance P Q a)) (a 49) (a 50) (a 51) (a 52).
Definition instance P Q a:=ArithmeticTypedLiftSetup.TypedLiftParameters P (source_instance P a) (new_source_instance P Q a) (worker_instance P Q a) (target_instance P Q a) (new_target_instance P Q a).
Ltac sum_cover := first [apply reflexive|lazymatch goal with
 | |-derives ?G (Le ?x (Add ?y ?z)) => first
  [refine (transitive G x y (Add y z) _ (extend_right G y z));sum_cover
  |refine (transitive G x z (Add y z) _ (ArithmeticDigitBounds.extend_left G y z));sum_cover]
 end].
Definition enlarged_syntax G P Q a : derives G (Le (syntax_bound Q) (syntax_bound (enlarged_instance P Q a))).
Proof.
 eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover].
 unfold enlarged_seed;sum_cover.
Defined.
Definition enlarged_normal G P Q a : derives G (Le (normal_bound Q) (normal_bound (enlarged_instance P Q a))).
Proof.
 eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover].
 unfold enlarged_seed;sum_cover.
Defined.
Definition enlarged_worker G P Q a : derives G (Le (worker_bound Q) (worker_bound (enlarged_instance P Q a))).
Proof.
 change (derives G (Le (worker_bound Q) (enlarged_seed P Q (source_instance P a)))).
 unfold enlarged_seed;sum_cover.
Defined.
Definition enlarged_entry G P Q a : derives G (Le (entry_bound Q) (entry_bound (enlarged_instance P Q a))).
Proof.
 eapply transitive;[|apply ArithmeticTypedModelSyntax.entry_cover].
 unfold enlarged_seed;sum_cover.
Defined.
Definition input_cover G P Q a : derives G (Le
 (ArithmeticTypingShiftSetup.shift_bound (source_instance P a))
 (ArithmeticWorkerConstructionSyntax.range_bound (worker_instance P Q a))).
Proof.
 eapply transitive;[|apply ArithmeticWorkerConstructionLimits.source_worker_cover].
 apply successor_right,successor_right.
 change (derives G (Le (ArithmeticTypingShiftSetup.shift_bound (source_instance P a)) (enlarged_seed P Q (source_instance P a)))).
 unfold enlarged_seed;sum_cover.
Defined.
Definition ready G P Q a
 (MP:derives G (conditions P))
 (MS:derives G (ArithmeticTypingShiftSetup.conditions (source_instance P a)))
 (MV:derives G (ArithmeticWorkerConstructionSetup.conditions (worker_instance P Q a)))
 (MT:derives G (ArithmeticTypingShiftSetup.conditions (target_instance P Q a)))
 (MJ:derives G (conditions (new_source_instance P Q a)))
 (MK:derives G (conditions (new_target_instance P Q a))) :
 derives G (ArithmeticTypedLiftSetup.conditions (instance P Q a)).
Proof.
 unfold ArithmeticTypedLiftSetup.conditions.
 apply and_intro;[exact MP|].
 apply and_intro;[exact MS|].
 apply and_intro;[apply extend_right|].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[exact MJ|].
 apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold new_source_seed;sum_cover|].
 apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold new_source_seed;sum_cover|].
 apply and_intro;[exact MV|].
 apply and_intro;[exact MT|].
 apply and_intro;[exact MK|].
 apply and_intro.
 - eapply transitive;[|eapply ArithmeticTypingShiftCarrier.replacement_shift_bound;exact MT].
   eapply transitive;[|eapply ArithmeticTypingShiftCarrier.source_replacement_bound;exact MT].
   change (derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport (worker_instance P Q a))) (target_seed P (worker_instance P Q a)))).
   unfold target_seed;sum_cover.
 - apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold new_target_seed;sum_cover|].
   apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold new_target_seed;sum_cover|].
   apply and_intro;[change (derives G (Le (ArithmeticWorkerConstructionSetup.destination_bound (worker_instance P Q a)) (new_target_seed (target_instance P Q a) (worker_instance P Q a))));unfold new_target_seed;sum_cover|].
   apply and_intro;[change (derives G (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source (worker_instance P Q a))) (target_seed P (worker_instance P Q a))));unfold target_seed;sum_cover|].
   apply and_intro;[change (derives G (Le (normal_bound (ArithmeticWorkerConstructionSetup.source (worker_instance P Q a))) (target_seed P (worker_instance P Q a))));unfold target_seed;sum_cover|].
   apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold new_source_seed;sum_cover|].
   apply and_intro;[apply input_cover|].
   apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.entry_cover];unfold new_target_seed;sum_cover|].
   apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold new_source_seed;sum_cover|].
   apply and_intro;[change (derives G (Le (syntax_bound P) (target_seed P (worker_instance P Q a))));unfold target_seed;sum_cover|apply eq_reflexivity].
Defined.
End ArithmeticTypedLiftModelLimits.
Print Assumptions ArithmeticTypedLiftModelLimits.ready.
