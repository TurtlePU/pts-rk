(** Every standard numeral satisfies the selected virtual class in plain R. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic Certificates Selector StandardLevel.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma compare_at {n} G (t:term n) k :
 derives G(disjunction(less_equal t(numeral k))(less_equal(numeral k)t)).
Proof.
 pose proof(universal_elim _ G _ t(theory _ _ _ (ax_compare k)))as H.
 unfold instantiate in H;cbn [fsubst tsubst flat_disjunction fold_right neg fin_match]in H;rewrite subst_numeral in H.
 apply(flat_cases G [less_equal t(numeral k);less_equal(numeral k)t]);[exact H|].
 intros A [<-|[<-|[]]];[apply disjunction_left|apply disjunction_right];apply here_rule.
Qed.
Lemma no_gap {n} G (t:term n) k :
 derives G(disjunction(less_equal t(numeral k))(less_equal(numeral(S k))t)).
Proof.
 eapply disjunction_elim;[exact(compare_at G t(S k))| |apply disjunction_right,here_rule].
 apply(bound_cases _ (S k) t);[apply here_rule|].
 intros j H. destruct(Nat.eq_dec j(S k))as [->|N].
 - apply disjunction_right.
   pose(A:=Le(V 1)(V 0)). exact(replace_name _ (two t (numeral(S k))) 0 A _ _ (eq_sym_rule _ _ _ (here_rule _ _))
        (numeral_order _ _ _ ltac:(reflexivity))).
 - apply disjunction_left.
   pose(A:=Le(V 0)(V 1)). exact(replace_name _ (two t (numeral k)) 0 A _ _ (eq_sym_rule _ _ _ (here_rule _ _))
        (numeral_order _ j k ltac:(lia))).
Qed.
Lemma compare_ground v :
 proves v(All 12(Either(Le(V 12)(V 0))(Le(V 0)(V 12)))).
Proof. intros n G;apply universal_intro;cbn [fm tm]; unfold up,set,names; cbn;rewrite rename_numeral;apply compare_at. Qed.
Lemma order_ground v : proves v(order(V 0)).
Proof.
 unfold order;repeat apply both.
 - apply le_yes;reflexivity.
 - apply bounded_intro;[discriminate|intros i I]. apply bounded_intro;[discriminate|intros j J].
   apply le_yes;change(j<=v 0);change(j<=i)in J;lia.
 - intros n G;apply universal_intro;cbn [fm tm];unfold up,set,names;cbn;rewrite rename_numeral;apply no_gap.
 - apply(compare_ground v).
 - apply bounded_intro;[discriminate|intros i I]. destruct(Nat.eq_dec i(v 0))as [E|N].
   + apply consequent,eq_yes;exact E.
   + apply vacuous,le_no;change(i<v 0);lia.
Qed.
Lemma arithmetic_ground v : proves v(arithmetic(V 0)).
Proof.
 apply bounded_intro;[discriminate|intros i I]. apply both.
 - destruct i as [|i];[apply either_l,eq_yes;reflexivity|].
   apply either_r,(put _ _ _ i),both;[apply le_yes;change(i<=v 0);lia|apply eq_yes;reflexivity].
 - apply bounded_intro;[discriminate|intros j J].
   unfold arv;repeat apply both.
   + apply eq_no;cbn [value];discriminate.
   + destruct(Nat.eq_dec i j)as [->|N];[apply consequent,eq_yes;reflexivity|].
     apply vacuous,eq_no;change(S i<>S j);lia.
   + apply eq_yes;change(i+0=i);lia.
   + apply eq_yes;change(i+S j=S(i+j));lia.
   + apply eq_yes;change(i*0=0);lia.
   + apply eq_yes;change(i*S j=i*j+i);nia.
Qed.
Lemma local_ground v : proves v local.
Proof.
 apply both;[apply order_ground|]. apply both;[apply arithmetic_ground|].
 apply(put _ _ _ (FiniteCodes.tower(S(v 0)))),level_at;reflexivity.
Qed.
Theorem all_standard n G k : @derives n G (good(numeral k)).
Proof.
 pose(v:=set(set(fun _=>0)0 k)11 k).
 assert(P:proves v good_template).
 { apply both;[apply local_ground|apply bounded_intro;[discriminate|intros;apply local_ground]]. }
 eapply eq_ind_r;[exact(P n G)|apply fm_ext;intro i;unfold names,valuation,empty,v,set;
 destruct(i=?11),(i=?0);reflexivity].
Qed.
Corollary zero_good : derives [] (good (@zero 0)).
Proof. exact(all_standard 0 [] 0). Qed.
Print Assumptions all_standard.
Print Assumptions zero_good.
