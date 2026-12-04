(** Data-sensitive prices before any residual pass: direct offsets are
    measured by the original input, independently of their fixed tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticOffsetShiftEnvelopes ArithmeticShiftEnvelopes ArithmeticSubstitutionModelRecovery ArithmeticPairEnvelope
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticOffsetContextBounds
 ArithmeticFixedOriginOperations ArithmeticFixedOriginSyntax ArithmeticOffsetContextSetup ArithmeticProjectedBinderOffsets.
Module ArithmeticProjectedInputPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation it:=iterate.
Local Abbreviation exponent:=ArithmeticOffsetShiftEnvelopes.exponent.
Definition output d n t:=Exp (exponent d n t).
Lemma output_sub d n t f:subst_term f (output d n t)=output (subst_term f d)(subst_term f n)(subst_term f t).
Proof. unfold output,exponent;cbn [subst_term];rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma offset_height:height (output (Var 0)(Var 1)(Var 2))=21. Proof. vm_compute;reflexivity. Qed.
Lemma recovery_height:height (ArithmeticSubstitutionModelRecovery.size (Var 0))=153. Proof. vm_compute;reflexivity. Qed.
Definition direct G P n D x A d u (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) (H:derives G (ArithmeticTypingOffsetOrigin.origin P n D x A))
 (D0:derives G (Le d (amount P))) (O:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d x u)):
 derives G (Le u (output d n x)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticOffsetContextBounds.offset_envelope G (contexts (ArithmeticTypingOffsetReamount.at_amount P d Zero)) n Zero x u
 (ArithmeticTypingOffsetReamount.context_ready G P d Zero M D0) (zero _ _) (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M H) O)].
Qed.
Theorem offset_cost G d n x B (D:derives G (Le d B)) (N:derives G (Le n B)) (X:derives G (Le x B)):
 derives G (Le (output d n x)(it 21 B)).
Proof.
 pose (f:=fun i:nat=>match i with 0=>d|1=>n|_=>x end).
 pose proof (expression_bound (output (Var 0)(Var 1)(Var 2)) G f B ltac:(intros [|[|i]];[exact D|exact N|exact X])) as v.
 rewrite output_sub,offset_height in v;exact v.
Qed.
Theorem raw_cost G C B (H:derives G (Le C B)):derives G (Le (ArithmeticSubstitutionModelRecovery.size C)(it 153 B)).
Proof. exact (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionModelRecovery.size_subst recovery_height _ _ _ H). Qed.
End ArithmeticProjectedInputPrice.
Print Assumptions ArithmeticProjectedInputPrice.direct.
Print Assumptions ArithmeticProjectedInputPrice.raw_cost.
