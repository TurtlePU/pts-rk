(** Exponent-free arithmetic expressions have a fixed affine cost on padded
    logarithmic envelopes. The proof constructs deductions in original EA. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticProductComparison ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope ArithmeticBoundedWorkerLogarithm ArithmeticReplacementCodeBudget.
Module ArithmeticPolynomialTermEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBoundedWorkerLogarithm.ArithmeticBoundedWorkerLogarithm.
Fixpoint depth t:=match t with
 |Var _|Zero|Exp _=>0|Succ t=>S (depth t)
 |Add s t|Mul s t=>S (Nat.max (depth s) (depth t)) end.
Definition depth_monotone k j (H:k<=j) : forall G e,derives G (Le (level k e) (level j e)).
Proof.
 revert k H;induction j;intros [|k] H G e.
 - apply reflexive.
 - exfalso;lia.
 - apply level_increases.
 - apply next_monotone,IHj;lia.
Defined.
Definition product G e s t (HS:derives G (envelope e s)) (HT:derives G (envelope e t)) : derives G (envelope (next e) (Mul s t)).
Proof.
 eapply ArithmeticPolynomialShiftEnvelope.below;[|exact (pair_envelope G e s t HS HT)].
 eapply transitive with (t:=Mul (Add s t) (Add s t)).
 - apply ArithmeticProductComparison.monotone;[apply extend_right|apply extend_left].
 - unfold pair_term;eapply transitive;[apply extend_left|apply extend_right].
Defined.
Definition expression t : forall d G sigma e,degree t=Some d -> derives G (Le (numeral 5) e) ->
 (forall i,derives G (envelope e (sigma i))) -> derives G (envelope (level (depth t) e) (subst_term sigma t)).
Proof.
 induction t;intros d G sigma e HD HE HS;cbn [depth subst_term].
 - apply HS.
 - exact (small_literal G e 0 ltac:(lia) HE).
 - apply ArithmeticPolynomialShiftEnvelope.successor;eapply IHt;[exact HD|exact HE|exact HS].
 - cbn [degree] in HD;destruct (degree t1) as [d1|] eqn:H1;[|discriminate];destruct (degree t2) as [d2|] eqn:H2;[|discriminate].
   apply ArithmeticPolynomialShiftEnvelope.sum.
   + eapply enlarge;[apply depth_monotone,Nat.le_max_l|eapply IHt1;[reflexivity|exact HE|exact HS]].
   + eapply enlarge;[apply depth_monotone,Nat.le_max_r|eapply IHt2;[reflexivity|exact HE|exact HS]].
 - cbn [degree] in HD;destruct (degree t1) as [d1|] eqn:H1;[|discriminate];destruct (degree t2) as [d2|] eqn:H2;[|discriminate].
   apply product.
   + eapply enlarge;[apply depth_monotone,Nat.le_max_l|eapply IHt1;[reflexivity|exact HE|exact HS]].
   + eapply enlarge;[apply depth_monotone,Nat.le_max_r|eapply IHt2;[reflexivity|exact HE|exact HS]].
 - discriminate.
Defined.
Definition affine_rate k:=numeral (4*k).
Definition level_gain k : forall G e,derives G (Le (level k e) (ArithmeticReplacementCodeBudget.gain (affine_rate k) e)).
Proof.
 induction k;intros G e;[apply ArithmeticReplacementCodeBudget.input_lower|].
 unfold affine_rate;replace (4*S k)%nat with (S (S (S (S (4*k))))) by lia.
 change (derives G (Le (next (level k e)) (ArithmeticReplacementCodeBudget.gain (Succ (Succ (Succ (Succ (numeral (4*k)))))) e))).
 eapply transitive;[apply next_monotone,IHk|].
 eapply transitive;[apply next_increases|apply ArithmeticReplacementCodeBudget.binary_gain].
Defined.
Definition affine t d G sigma e (HD:degree t=Some d) (HE:derives G (Le (numeral 5) e))
 (HS:forall i,derives G (envelope e (sigma i))) : derives G
 (envelope (ArithmeticReplacementCodeBudget.gain (affine_rate (depth t)) e) (subst_term sigma t)).
Proof. eapply enlarge;[apply level_gain|exact (expression t d G sigma e HD HE HS)]. Defined.
End ArithmeticPolynomialTermEnvelope.
Print Assumptions ArithmeticPolynomialTermEnvelope.expression.
Print Assumptions ArithmeticPolynomialTermEnvelope.affine.
