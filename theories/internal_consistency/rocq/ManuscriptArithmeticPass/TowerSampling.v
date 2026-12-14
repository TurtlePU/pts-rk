(** Collect selected digits of one supplied tower into the consecutive
    positions used by the pass induction. The table is built in object EA. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionOrder ArithmeticMultiplicationOrder ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticSourceModelWitnesses ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceActions ArithmeticFiniteChoice
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticFiniteComprehension ArithmeticPrefixRules ArithmeticDomainDeductions ArithmeticTreeCodes ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Record tower := window {top:term; maximum:term; radix:term; physical:term; base:term}.
Definition map_window f z:=window(f(top z))(f(maximum z))(f(radix z))(f(physical z))(f(base z)).
Definition index k z i:=Add(base z)(Mul(ArithmeticTreeCodes.numeral k)i).
Definition valid z:=ArithmeticTowerSyntax.segment (top z)(maximum z)(radix z)(physical z).
Definition selected k z i x:=digit(physical z)(radix z)(index k z i)x.
Definition relation k z:=selected k (map_window shift_term(map_window shift_term z))(Var 1)(Var 0).
Definition samples k z L h:=ArithmeticFiniteChoiceSyntax.rows (relation k z)L(Succ(maximum z))(maximum z)(Succ h).
Definition limit z h:=Exp(Mul(Succ(maximum z))(Succ h)).
Lemma index_ren k z i f:rn f(index k z i)=index k(map_window(rn f)z)(rn f i).
Proof. unfold index;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma index_sub k z i f:st f(index k z i)=index k(map_window(st f)z)(st f i).
Proof. unfold index;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma valid_ren z f:rename_formula f(valid z)=valid(map_window(rn f)z).
Proof. apply ArithmeticTowerRowSyntax.segment_rename. Qed.
Lemma selected_ren k z i x f:rename_formula f(selected k z i x)=selected k(map_window(rn f)z)(rn f i)(rn f x).
Proof. unfold selected;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,index_ren;reflexivity. Qed.
Lemma selected_sub k z i x f:subst_formula f(selected k z i x)=selected k(map_window(st f)z)(st f i)(st f x).
Proof. unfold selected;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,index_sub;reflexivity. Qed.
Ltac maps:=unfold map_window;cbn [top maximum radix physical base].
Lemma rel_ren k z f:rename_formula(lift_rename(lift_rename f))(relation k z)=relation k(map_window(rn f)z).
Proof. unfold relation;rewrite selected_ren;maps;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma samples_ren k z L h f:rename_formula f(samples k z L h)=samples k(map_window(rn f)z)(rn f L)(rn f h).
Proof. unfold samples;rewrite ArithmeticFiniteChoiceActions.rows_rename,rel_ren;reflexivity. Qed.
Lemma index_mono k G z i j (E:derives G(Le i j)):derives G(Le(index k z i)(index k z j)).
Proof. apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,E. Qed.

Lemma collect k G z h (Sg:derives G(valid z))(end_at:derives G(Le(index k z h)(top z))):
 derives G(ArithmeticFiniteChoiceSyntax.collection (relation k z)(maximum z)(Succ h)).
Proof.
 apply ArithmeticFiniteChoice.total;[apply ArithmeticBoundedDigits.digit_bounded|].
 apply all_intro,imp_intro,imp_intro.
 pose (q:=map_window shift_term z).
 pose proof(renaming _ _ S Sg)as sg;rewrite valid_ren in sg.
 pose proof(renaming _ _ S end_at)as last;cbn [rename_formula] in last;rewrite index_ren in last.
 match goal with |-derives ?J _=>
 assert (room:derives J(Le(index k q(Var 0))(top q)))by
 (eapply transitive;[apply index_mono,ArithmeticDiscreteOrder.reflects,here|do 2 apply under;exact last]);
 pose proof(ArithmeticTowerRowSyntax.node_digits J _ _ _ _ (ArithmeticTowerRowSyntax.segment_node J _ _ _ _ _ ltac:(do 2 apply under;exact sg) room))as D end.
 unfold shift_term in D;rewrite index_ren in D;exact D.
Qed.

Definition with_samples k G z h Z (Sg:derives G(valid z))(H:derives G(Le(index k z h)(top z)))
 (go:forall J f,mv G J f->forall L,derives J(Le L(limit(map_window(rn f)z)(rn f h)))->
 derives J(samples k(map_window(rn f)z)L(rn f h))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(collect k G z h Sg H)|].
 eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));[eapply and_left,here|].
 unfold samples;rewrite <-rel_ren. eapply and_right,and_right,here.
Qed.

Definition with_sample k G z L h i Z (R:derives G(samples k z L h))(I:derives G(Le i h))
 (go:forall J f,mv G J f->forall x,derives J(Le x(rn f(maximum z)))->
 derives J(digit(rn f L)(Succ(rn f(maximum z)))(rn f i)x)->
 derives J(selected k(map_window(rn f)z)(rn f i)x)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ R (ArithmeticSuccessorDeductions.successor_monotone _ _ _ I))as D.
 unfold inst,ArithmeticFiniteChoiceSyntax.line,BEx in D;cbn [subst_formula] in D.
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst in D;unfold relation in D;rewrite selected_sub in D.
 unfold map_window in D;cbn [top maximum radix physical base] in D;rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term in D.
 eapply ex_elim;[exact D|];eapply(go _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));
 [eapply and_left,here|eapply and_left,and_right,here|eapply and_right,and_right,here].
Qed.

Lemma at_sample k G z L h i x (R:derives G(samples k z L h))(I:derives G(Le i h))
 (D:derives G(digit L(Succ(maximum z))i x)):
 derives G(And(selected k z i x)(Le x(maximum z))).
Proof.
 eapply(with_sample _ _ _ _ _ _ _ R I);intros J f m y B compact original.
 cbn [rename_formula];rewrite selected_ren.
 pose proof(m _ D)as read;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in read.
 pose(eqv:=ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ compact read).
 apply and_intro;[eapply ArithmeticFiniteComprehension.value_equality;[exact eqv|exact original]|
 eapply left_equality;[exact eqv|exact B]].
Qed.
Lemma in_table k G z L h i x (R:derives G(samples k z L h))(I:derives G(Le i h))
 (D:derives G(selected k z i x)):derives G(digit L(Succ(maximum z))i x).
Proof.
 eapply(with_sample _ _ _ _ _ _ _ R I);intros J f m y B compact original.
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
 pose proof(m _ D)as read;rewrite selected_ren in read.
 eapply ArithmeticFiniteComprehension.value_equality;[exact(ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ original read)|exact compact].
Qed.
