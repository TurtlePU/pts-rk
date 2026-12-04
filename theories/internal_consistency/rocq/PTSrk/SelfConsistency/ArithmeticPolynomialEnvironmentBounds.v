(** Polynomial capacities for all entries and heads of environment lifting.
    The source original-model carrier does not enter either destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticPairSquaring
 ArithmeticScopePolynomialRecovery ArithmeticPolynomialShiftSyntax.
Module ArithmeticPolynomialEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition original C:=ArithmeticPolynomialShiftSyntax.capacity C C.
Definition worker C:=Add (query EnvShift [C;ArithmeticPairSquaring.square C])
 (query EnvScope [Succ C;C;ArithmeticPairSquaring.square C]).
Lemma original_rename C f : rename_term f (original C)=original (rename_term f C).
Proof. unfold original;rewrite ArithmeticPolynomialShiftSyntax.capacity_rename;reflexivity. Qed.
Lemma original_subst C f : subst_term f (original C)=original (subst_term f C).
Proof. unfold original;rewrite ArithmeticPolynomialShiftSyntax.capacity_subst;reflexivity. Qed.
Lemma worker_rename C f : rename_term f (worker C)=worker (rename_term f C).
Proof. unfold worker,query,ArithmeticPairSquaring.square;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma worker_subst C f : subst_term f (worker C)=worker (subst_term f C).
Proof. unfold worker,query,ArithmeticPairSquaring.square;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition numeric_monotone G x y (H:derives G (Le x y)) :
 derives G (Le (ArithmeticScopePolynomialRecovery.capacity x) (ArithmeticScopePolynomialRecovery.capacity y)).
Proof.
 apply ArithmeticAdditionOrder.monotone;[exact H|].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact H|apply pair_monotone;[exact H|apply reflexive]]].
Defined.
Definition query_monotone G n t m u (HN:derives G (Le n m)) (HT:derives G (Le t u)) :
 derives G (Le (ArithmeticPolynomialShiftSyntax.query n t) (ArithmeticPolynomialShiftSyntax.query m u)).
Proof.
 apply ArithmeticAdditionOrder.monotone.
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|]]].
   apply pair_monotone;[apply ArithmeticPairSquaring.monotone;exact HT|apply reflexive].
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact HN|]].
   apply pair_monotone;[apply ArithmeticPairSquaring.monotone;exact HT|apply reflexive].
Defined.
Definition shift_cover G C V n t (HC:derives G (Le (original C) V))
 (HN:derives G (Le n C)) (HT:derives G (Le t C)) :
 derives G (Le (ArithmeticPolynomialShiftSyntax.capacity n t) V).
Proof. eapply transitive with (t:=original C);[apply numeric_monotone,query_monotone;assumption|exact HC]. Defined.
Definition output_bound G C E F (HE:derives G (Le E C))
 (HF:derives G (Le F (ArithmeticPairSquaring.square E))) : derives G (Le F (ArithmeticPairSquaring.square C)).
Proof. eapply transitive;[exact HF|apply ArithmeticPairSquaring.monotone;exact HE]. Defined.
Definition shift_head G C E F (HE:derives G (Le E C))
 (HF:derives G (Le F (ArithmeticPairSquaring.square E))) : derives G (Le (query EnvShift [E;F]) (worker C)).
Proof.
 eapply transitive;[|apply extend_right].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HE|]].
 apply pair_monotone;[exact (output_bound G C E F HE HF)|apply reflexive].
Defined.
Definition scope_head G C n k E F (HN:derives G (Le n C)) (HK:derives G (Le k C))
 (HE:derives G (Le E C)) (HF:derives G (Le F (ArithmeticPairSquaring.square E))) :
 derives G (Le (query EnvScope [Succ n;k;F]) (worker C)).
Proof.
 eapply transitive;[|apply extend_left].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact HN|]].
 apply pair_monotone;[exact HK|apply pair_monotone;[exact (output_bound G C E F HE HF)|apply reflexive]].
Defined.
End ArithmeticPolynomialEnvironmentBounds.
Print Assumptions ArithmeticPolynomialEnvironmentBounds.shift_cover.
Print Assumptions ArithmeticPolynomialEnvironmentBounds.scope_head.
