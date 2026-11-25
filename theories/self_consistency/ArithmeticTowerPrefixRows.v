(** The finite copy of the tower is a tower segment in its own right.
    Every link is recovered at the original row and checked again at the
    reduced digit width. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerRowValues ArithmeticTowerPrefixDigits ArithmeticSourceWindowBudget ArithmeticNormalHistoryTraversal
 ArithmeticFusedZeroFrameWitnesses ArithmeticCallBounds ArithmeticSourceModelWitnesses.
Module ArithmeticTowerPrefixRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerPrefixDigits.ArithmeticTowerPrefixDigits.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac carry m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition node_intro G U b v i x (B:derives G (Le x v)) (D:derives G (digitF U b i x)) (V:derives G (value U b v i x)):derives G (node U b v i).
Proof. rewrite node_exact;apply (ex_intro _ _ x);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite selected_subst,!instantiate_shift_term;
 apply and_intro;[exact B|apply and_intro;assumption]. Defined.
Definition link_intro G U b v i x j y (E:derives G (Eq i (Succ j))) (B:derives G (Le y v)) (D:derives G (digitF U b j y))
 (V:derives G (Eq x (Exp y))):derives G (link U b v i x).
Proof.
 unfold link;apply (ex_intro _ _ j);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[eapply right_equality;[apply symmetry;exact E|apply successor_right,reflexive]|].
 apply and_intro;[exact E|]. apply (ex_intro _ _ y);unfold inst,BEx;cbn [subst_formula subst_term replace_zero].
 rewrite bounded_digit_subst,bounded_digit_subst;cbn [subst_term replace_zero lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term.
 apply and_intro;[exact B|apply and_intro;assumption].
Defined.
Definition successor_value G h M b T k v U i x j (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v))
 (R:derives G (rows T b U v k)) (I:derives G (Le i k)) (D:derives G (digitF T b i x))
 (E:derives G (Eq i (Succ j))):derives G (value U (Succ v) v i x).
Proof.
 assert (L:derives G (Le j k)) by (eapply transitive;[|exact I];eapply right_equality;[apply symmetry;exact E|apply successor_right,reflexive]).
 eapply (choose_digit G h M b T k v j);[exact Sg|exact K|exact V|exact L|];intros C f m y B DY;rewrite value_rename.
 apply or_right;eapply link_intro;[exact (m _ E)|exact B|eapply retrieve;[carry m R rows_ren|exact (m _ L)|exact DY]|].
 eapply ArithmeticTowerRowValues.successor;[carry m Sg segment_rename|eapply left_equality;[exact (m _ E)|eapply transitive;[exact (m _ I)|exact (m _ K)]]|
 eapply digit_index;[exact (m _ E)|carry m D bounded_digit_rename]|exact DY].
Defined.
Definition copy_value G h M b T k v U i x (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v))
 (R:derives G (rows T b U v k)) (I:derives G (Le i k)) (D:derives G (digitF T b i x)):derives G (value U (Succ v) v i x).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - apply or_left,and_intro;[apply here|]. eapply ArithmeticTowerRowValues.initial;[apply under;exact Sg|eapply digit_index;[apply here|apply under;exact D]].
 - eapply ex_elim;[apply here|];unfold shift_formula;rewrite value_rename.
   match goal with |-derives (?A::?C) _=>assert (m:move G (A::C) S) by (intros F Y;apply under,renaming,under;exact Y) end.
   eapply (successor_value _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term k) (shift_term v) (shift_term U) _ _ (Var 0));
   [carry m Sg segment_rename|exact (m _ K)|carry m V bounded_digit_rename|carry m R rows_ren|exact (m _ I)|carry m D bounded_digit_rename|eapply and_right;apply here].
Defined.
Definition copy_node G h M b T k v U i (Sg:derives G (segment h M b T)) (K:derives G (Le k h)) (V:derives G (digitF T b k v))
 (R:derives G (rows T b U v k)) (I:derives G (Le i k)):derives G (node U (Succ v) v i).
Proof.
 eapply (choose_digit G h M b T k v i);[exact Sg|exact K|exact V|exact I|];intros C f m x B D;rewrite node_rename.
 eapply (node_intro _ _ _ _ _ x);[exact B|eapply retrieve;[carry m R rows_ren|exact (m _ I)|exact D]|].
 eapply (copy_value _ (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f k));
 [carry m Sg segment_rename|exact (m _ K)|carry m V bounded_digit_rename|carry m R rows_ren|exact (m _ I)|exact D].
Qed.
End ArithmeticTowerPrefixRows.
Print Assumptions ArithmeticTowerPrefixRows.copy_node.
