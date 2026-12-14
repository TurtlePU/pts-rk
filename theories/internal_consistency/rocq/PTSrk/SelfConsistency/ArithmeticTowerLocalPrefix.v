(** A tower certified in a larger ambient workspace can be cut at any
    observed row. Its value there suffices for its own workspace, and all
    earlier digits agree with their original values. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticMultiplicationOrder ArithmeticExponentLaws
 ArithmeticCallBounds ArithmeticClauseFormula ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticTowerPrefixDigits ArithmeticTowerPrefixRows
 ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceActions ArithmeticGroundHornSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticTowerLocalPrefix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerPrefixDigits.ArithmeticTowerPrefixDigits.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition witness b T k v U:=And (segment k v (Succ v) U) (rows T b U v k).
Definition result b T k v:=BEx (workspace v) (witness (shift_term b) (shift_term T) (shift_term k) (shift_term v) (Var 0)).
Lemma witness_ren b T k v U f:rename_formula f (witness b T k v U)=witness (rename_term f b) (rename_term f T) (rename_term f k) (rename_term f v) (rename_term f U).
Proof. unfold witness;cbn [rename_formula];rewrite segment_rename,rows_ren;reflexivity. Qed.
Lemma old_sub b T f:subst_formula (lift_subst (lift_subst f)) (old_row T b)=old_row (subst_term f T) (subst_term f b).
Proof. unfold old_row;change (lift_subst (lift_subst f)) with (ArithmeticGroundHornSyntax.lifts 2 f);rewrite bounded_digit_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma witness_sub b T k v U f:subst_formula f (witness b T k v U)=witness (subst_term f b) (subst_term f T) (subst_term f k) (subst_term f v) (subst_term f U).
Proof. unfold witness,rows;cbn [subst_formula];rewrite segment_subst,ArithmeticFiniteChoiceSyntax.rows_subst,old_sub;reflexivity. Qed.
Lemma result_ren b T k v f:rename_formula f (result b T k v)=result (rename_term f b) (rename_term f T) (rename_term f k) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite witness_ren,!rename_shift;reflexivity. Qed.
Definition height_bound G h M b T k v (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (D:derives G (digitF T b k v)):derives G (Le k v).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|].
 exact (ArithmeticWorkerBodyRows.observed _ _ _ _ _ _ _ (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ Sg K) D). Defined.
Definition form G h M b T k v U (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (D:derives G (digitF T b k v))
 (R:derives G (rows T b U v k)) (B:derives G (Le (Succ U) (Exp (Mul (Succ v) (Succ k))))):derives G (result b T k v).
Proof.
 pose proof (height_bound _ _ _ _ _ _ _ Sg K D) as H.
 assert (W:derives G (Le U (workspace v))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact B|];
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone;exact H).
 apply (ex_intro _ _ U);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite witness_sub,!instantiate_shift_term.
 apply and_intro;[exact W|apply and_intro;[|exact R]]. unfold segment;apply and_intro;[exact H|apply and_intro;[apply reflexive|apply and_intro;[exact W|]]].
 apply all_intro,imp_intro.
 match goal with |-derives (?A::?C) _=>assert (m:move G (A::C) S) by (intros F Y;apply under,renaming;exact Y) end.
 eapply (ArithmeticTowerPrefixRows.copy_node _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term k) (shift_term v) (shift_term U) (Var 0)).
 - pose proof (m _ Sg) as s;rewrite segment_rename in s;exact s. - exact (m _ K).
 - pose proof (m _ D) as s;rewrite bounded_digit_rename in s;exact s. - pose proof (m _ R) as s;rewrite rows_ren in s;exact s. - apply here.
Defined.
Theorem construct G h M b T k v (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (D:derives G (digitF T b k v)):derives G (result b T k v).
Proof.
 pose proof (gather G h M b T k v Sg K D) as C;unfold collected,ArithmeticFiniteChoiceSyntax.collection,ArithmeticFiniteChoiceSyntax.insert2 in C;rewrite old_ren in C.
 eapply ex_elim;[exact C|];unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::?J) _=>assert (m:move G (A::J) S) by (intros F Y;apply under,renaming;exact Y);pose proof (here J A) as w end.
 eapply (form _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term k) (shift_term v) (Var 0)).
 - pose proof (m _ Sg) as s;rewrite segment_rename in s;exact s. - exact (m _ K).
 - pose proof (m _ D) as s;rewrite bounded_digit_rename in s;exact s. - do 2 eapply and_right;exact w. - eapply and_left;eapply and_right;exact w.
Qed.
Definition with_prefix G h M b T k v Z (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (D:derives G (digitF T b k v))
 (go:forall J f,move G J f->forall U,derives J (segment (rename_term f k) (rename_term f v) (Succ(rename_term f v)) U)->
 derives J (rows (rename_term f T) (rename_term f b) U (rename_term f v) (rename_term f k))->derives J (rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact (construct G h M b T k v Sg K D)|];eapply (go _ S _ (Var 0));[eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
 Unshelve. intros F Y;apply under,renaming;exact Y. Defined.
End ArithmeticTowerLocalPrefix.
Print Assumptions ArithmeticTowerLocalPrefix.construct.
Print Assumptions ArithmeticTowerLocalPrefix.with_prefix.
