(** Re-encode the digits through a chosen row at the width of that row's
    value. Bounded finite choice uses the old digit equation as its matrix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticSourceWindowBudget ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoice ArithmeticFiniteChoiceRows
 ArithmeticFiniteChoiceConstruction ArithmeticFiniteChoiceActions ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticFiniteComprehension ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFusedZeroFrameWitnesses ArithmeticClauseFormula.
Module ArithmeticTowerPrefixDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Lemma twice t:shift_term (shift_term t)=up 2 t. Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Definition old_row T b:=digitF (up 2 T) (up 2 b) (Var 1) (Var 0).
Definition rows T b U v k:=ArithmeticFiniteChoiceSyntax.rows (old_row T b) U (Succ v) v (Succ k).
Definition collected T b v k:=ArithmeticFiniteChoiceSyntax.collection (old_row T b) v (Succ k).
Lemma old_ren T b f:rename_formula (lift_rename (lift_rename f)) (old_row T b)=old_row (rename_term f T) (rename_term f b).
Proof. unfold old_row;change (lift_rename (lift_rename f)) with (ArithmeticClauseRenaming.lift_many 2 f);rewrite bounded_digit_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma rows_ren T b U v k f:rename_formula f (rows T b U v k)=rows (rename_term f T) (rename_term f b) (rename_term f U) (rename_term f v) (rename_term f k).
Proof. unfold rows;rewrite ArithmeticFiniteChoiceActions.rows_rename,old_ren;reflexivity. Qed.
Definition choose_digit G h M b T k v i Z (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v))
 (I:derives G (Le i k)) (go:forall J f,move G J f->forall x,derives J (Le x (rename_term f v))->
 derives J (digitF (rename_term f T) (rename_term f b) (rename_term f i) x)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[apply node_digits;exact (segment_node G h M b T i Sg (transitive _ _ _ _ I K))|].
 match goal with |-derives (?A::?C) _=>assert (m:move G (A::C) S) by (intros F Y;apply under,renaming;exact Y) end.
 eapply (go _ S m (Var 0));[|eapply and_right;apply here].
 eapply (ArithmeticSourceWindowBudget.repeated 0 _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term i) (shift_term k));
 [pose proof (m _ Sg) as s;rewrite segment_rename in s;exact s|exact (m _ I)|exact (m _ K)|eapply and_right;apply here|pose proof (m _ V) as d;rewrite bounded_digit_rename in d;exact d].
Defined.
Definition offers G h M b T k v (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v)):
 derives G (ArithmeticFiniteChoiceSyntax.offers (old_row T b) v (Succ k)).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives (?A::?B::?C) _=>assert (m:move G (A::B::C) S) by (intros F Y;do 2 apply under;apply renaming;exact Y) end.
 eapply (choose_digit _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term k) (shift_term v) (Var 0));
 [pose proof (m _ Sg) as s;rewrite segment_rename in s;exact s|exact (m _ K)|pose proof (m _ V) as d;rewrite bounded_digit_rename in d;exact d|apply ArithmeticDiscreteOrder.reflects,here|].
 intros J f j x B D. unfold old_row,BEx;cbn [rename_formula rename_term];rewrite bounded_digit_rename.
 apply (ex_intro _ _ x);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite bounded_digit_subst;cbn [subst_term replace_zero].
 apply and_intro;[rewrite rename_shift,instantiate_shift_term;exact B|].
 rewrite <-!twice,!rename_shift,!instantiate_shift_term;cbn [rename_term lift_rename subst_term replace_zero]. exact D.
Defined.
Theorem gather G h M b T k v (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v)):derives G (collected T b v k).
Proof. apply ArithmeticFiniteChoice.total;[apply digit_bounded|exact (offers G h M b T k v Sg K V)]. Qed.
Definition retrieve G T b U v k i x (R:derives G (rows T b U v k)) (I:derives G (Le i k)) (D:derives G (digitF T b i x)):
 derives G (digitF U (Succ v) i x).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ (Succ k) i R (ArithmeticSuccessorDeductions.successor_monotone _ _ _ I)) as L.
 unfold inst,ArithmeticFiniteChoiceSyntax.line,BEx in L;cbn [subst_formula subst_term lift_subst] in L;unfold old_row in L.
 rewrite !bounded_digit_subst in L;cbn [subst_term replace_zero lift_subst] in L;fold shift_term in L;rewrite ?ArithmeticDigitSubstitution.lift_shift,?instantiate_shift_term in L.
 rewrite <-!twice,!ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term in L.
 pose proof (renaming _ _ S D) as d;rewrite bounded_digit_rename in d.
 eapply ex_elim;[exact L|];unfold shift_formula;rewrite bounded_digit_rename.
 match goal with |-derives (?A::?C) _=>pose proof (here C A) as l end.
 eapply ArithmeticFiniteComprehension.value_equality;[|exact (and_left _ _ _ (and_right _ _ _ l))].
 eapply digit_unique;[|apply under;exact d].
 pose proof (and_right _ _ _ (and_right _ _ _ l)) as o.
 exact o.
Defined.
End ArithmeticTowerPrefixDigits.
Print Assumptions ArithmeticTowerPrefixDigits.gather.
Print Assumptions ArithmeticTowerPrefixDigits.retrieve.
