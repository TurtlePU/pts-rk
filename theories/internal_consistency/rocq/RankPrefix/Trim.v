(** Recover a smaller code from the actual odd-division witnesses of the
    selected bit. Independent power tables can be compared on the old interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Interval Dyadic Edges Domain Singleton.
From RankMeet Require Import Rows Least.
From RankPrefix Require Division Bank.
Import FirstOrder FunctionalSyntax ListNotations.
Section WithMenu.
Variable menu : list form.
Local Abbreviation C := (Bank.condition menu).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Local Abbreviation mp u v := (implication_elim _ _ _ _ u v).
Local Ltac fetch e H P := constr:(mem C H P ltac:(cbn;tauto) _ e).
Definition paid:=unary Extra cap.
Definition small i:=bin Le(V i)cap.
Definition fits i j:=bin Le(V i)(V j).
Definition scale i p:=bin Power(V i)(V p).
Definition tail a p q r:=witness q a(witness r a(Division.odd_block a(V p)(V q)(V r))).
Definition outer a i p q r:=meet(bin Le(V p)a)(meet(scale i p)(tail a p q r)).
Definition quot a p q r:=meet(bin Le(V q)a)(witness r a(Division.odd_block a(V p)(V q)(V r))).
Definition rem a p q r:=meet(bin Le(V r)a)(Division.odd_block a(V p)(V q)(V r)).
Definition inputs i p q r:=[rem(V 4)p q r;quot(V 4)p q r;outer(V 4)i p q r].
Definition unequal:=no(bin Id(V 9)(V 6)).
Definition scaled:=[small 4;paid].
Definition retained:=all 9(imp unequal(imp(digit 9 4)(bin Bit(V 9)Division.y))).
Lemma prices H i p q r:
 seq C H(small 4)->seq C H paid->seq C H(outer(V 4)i p q r)->
 seq C H(quot(V 4)p q r)->seq C H(rem(V 4)p q r)->
 forall k,In k [i;p;q;r;4]->seq C H(small k).
Proof.
 intros X T P Q R k [<-|[<-|[<-|[<-|[<-|z]]]]];try contradiction;try exact X;
 intros n e;pose(gc:=good _ _ (lhs(T n e)));pose(f:=X n e);
 try exact(Cut.below_twice _ _ _ _ gc f (lhs(P n e)));
 try exact(Cut.below_twice _ _ _ _ gc f (lhs(Q n e)));
 try exact(Cut.below_twice _ _ _ _ gc f (lhs(R n e))).
 exact(Cut.below_twice _ _ _ _ gc (Cut.below_twice _ _ _ _ gc f(lhs(P n e)))(lhs(rhs(lhs(rhs(P n e)))))).
Qed.
Definition first:=inputs 6 20 21 22.
Definition second:=inputs 9 23 24 25.
Local Ltac banks e H :=
 let b:=fetch e H paid in pose(tab:=b);
 let f:=fetch e H (small 4) in pose(xfit:=f).
Local Ltac charge H e i p q r name :=
 let T:=constr:(mem C H paid ltac:(cbn;tauto)) in
 let X:=constr:(mem C H (small 4) ltac:(cbn;tauto)) in
 let P:=constr:(mem C H (outer(V 4)i p q r) ltac:(cbn;tauto)) in
 let Q:=constr:(mem C H (quot(V 4)p q r) ltac:(cbn;tauto)) in
 let R:=constr:(mem C H (rem(V 4)p q r) ltac:(cbn;tauto)) in
 assert(name:forall k,In k [i;p;q;r;4]->derives (map(read C e)H)(less_equal(e k)(e 32)))
 by(intros k h;exact(prices H i p q r X T P Q R k h _ e)).
Local Ltac charges H e := let name:=fresh "one" in charge H e 6 20 21 22 name.
Local Ltac other H e := let name:=fresh "two" in charge H e 9 23 24 25 name.
Local Notation "'given' H e P" := (mem C H P ltac:(cbn;tauto) _ e)
 (at level 10,H at level 0,e at level 0,P at level 0,only parsing).
Lemma division_at {n} ps G (e:nat->term n)(t:derives G(Bank.test ps(e 32))):derives G(read window e Division.laws).
Proof. pose(pr:=rhs(rhs t));erewrite agree;[exact pr|intros j hit;do 32(destruct j as [|j];[discriminate hit|]);destruct j;[reflexivity|discriminate hit]]. Qed.
Lemma lowers:seq C(first++scaled)(meet(bin Le Division.y(V 4))(no(bin Le(V 4)Division.y))).
Proof.
 intros n e;set(H:=first++scaled);banks e H;charges H e.
 pose(raw:=lhs(division_at _ _ e tab)).
 pose(h:=call window _ e [4;20;21;22] (imp Division.selected(meet(bin Le Division.y Division.x)(no(bin Le Division.x Division.y)))) raw (fun k (I:In k [4;20;21;22])=>one k ltac:(simpl in *;intuition congruence))).
 exact(mp h (rhs (given H e (rem(V 4)20 21 22)))).
Qed.
Definition either_multiple:=ex 26(meet(small 26)Division.related).
Lemma spacing:seq C(unequal::(second++first++scaled)) either_multiple.
Proof.
 intros n e;set(H:=unequal::(second++first++scaled));banks e H;charges H e;other H e.
 pose(A:=lhs(rhs (given H e (outer(V 4)6 20 21 22)))).
 pose(B:=lhs(rhs (given H e (outer(V 4)9 23 24 25)))).
 pose(calc:=rhs(lhs tab)).
 pose(l:=Dyadic.compare _ (e 32)(e 6)(e 20)(e 9)(e 23) calc (one 6 ltac:(simpl;auto))(one 20 ltac:(simpl;auto))(two 9 ltac:(simpl;auto))(two 23 ltac:(simpl;auto)) A B).
 pose(r:=Dyadic.compare _ (e 32)(e 9)(e 23)(e 6)(e 20) calc (two 9 ltac:(simpl;auto))(two 23 ltac:(simpl;auto))(one 6 ltac:(simpl;auto))(one 20 ltac:(simpl;auto)) B A).
 let v:=fetch e H unequal in pose(ne:=v).
 assert(put:forall G b,derives G(if b:bool then multiple(e 32)(e 20)(e 23) else multiple(e 32)(e 23)(e 20))->
 derives G(read C e either_multiple)).
 { intros G b m;destruct b; eapply existential_elim;try exact m.
   all:rewrite raised with(z:=fun j=>trename fsucc(e j))by reflexivity.
   all:apply(ex_at C _ _ 26 _ (variable fzero)),conjunction_intro;[exact(lhs(here_rule _ _))|].
   all:first [apply disjunction_left;exact(rhs(here_rule _ _))|apply disjunction_right;exact(rhs(here_rule _ _))]. }
 eapply disjunction_elim;[exact l|apply source_ex_falso;exact(mp(under _ _ _ ne)(eq_sym_rule _ _ _(here_rule _ _)))|].
 eapply disjunction_elim;[apply here_rule| |apply(put _ true),here_rule].
 eapply disjunction_elim;[apply under,under;exact r|apply source_ex_falso;exact(mp(under _ _ _ (under _ _ _ (under _ _ _ ne)))(here_rule _ _))|].
 eapply disjunction_elim;[apply here_rule| |apply(put _ false),here_rule].
 pose(g:=Cut.down _ _ _ (good _ _ (lhs tab))(one 20 ltac:(simpl;auto))).
 pose(cmp:=Cut.compare_at _ (e 20)(e 23)g).
 apply source_ex_falso;eapply disjunction_elim;[do 4 apply under;exact cmp| |];
 eapply implication_elim;[do 3 apply under;apply here_rule|apply here_rule|apply under,here_rule|apply here_rule].
Qed.
Definition both_inputs:=unequal::(second++first++scaled).
Lemma restore:seq C both_inputs(bin Bit(V 9)Division.y).
Proof.
 openw 26 (meet(small 26)Division.related);[exact spacing|].
 intros n e;set(H:=meet(small 26)Division.related::both_inputs);banks e H;charges H e;other H e.
 let v:=fetch e H (meet(small 26)Division.related) in pose(d:=v).
 assert(size:forall k,In k [4;20;21;22;23;24;25;26]->derives (map(read C e)H)(less_equal(e k)(e 32))).
 { intros k h;cbn in h;repeat destruct h as [<-|h];try contradiction;first[apply one;cbn;tauto|apply two;cbn;tauto|exact(lhs d)]. }
 pose(rule:=call window _ e [4;20;21;22;23;24;25;26] (imp Division.selected(imp(Division.odd_block Division.x Division.v Division.o Division.t)(imp Division.related Division.recovered))) (rhs(division_at _ _ e tab)) size).
 pose(out:=mp(mp(mp rule(rhs (given H e (rem(V 4)20 21 22))))(rhs (given H e (rem(V 4)23 24 25))))(rhs d)).
 change(derives (map(read C e)H)(read C e(ex 23(outer Division.y 9 23 27 28)))).
 apply(ex_at C _ _ 23 _ (e 23));rewrite self;apply conjunction_intro;[exact(lhs out)|].
 apply conjunction_intro;[exact(lhs(rhs (given H e (outer(V 4)9 23 24 25))))|exact(rhs out)].
Qed.
Lemma protect:seq C(first++scaled) retained.
Proof.
 intro_all;assume;assume.
 openw 23 (outer(V 4)9 23 24 25);[intros n e;apply here_rule|].
 openw 24 (quot(V 4)23 24 25);[apply(right _ _ (scale 9 23)),(right _ _(fits 23 4));hyp|].
 openw 25 (rem(V 4)23 24 25);[apply(right _ _(fits 24 4));hyp|inherited restore].
Qed.
Theorem deletion:seq C[small 2;paid] Least.deletion.
Proof.
 intro_all;assume;intro_all;assume.
 apply(have C _ (small 4)).
 { intros n e;exact(Cut.below_twice _ _ _ _(good _ _ (lhs ltac:(let proof := fetch e [digit 6 4;fits 4 2;small 2;paid] paid in exact proof)))
 ltac:(let proof := fetch e [digit 6 4;fits 4 2;small 2;paid] (small 2) in exact proof)ltac:(let proof := fetch e [digit 6 4;fits 4 2;small 2;paid] (fits 4 2) in exact proof)). }
 openw 20 (outer(V 4)6 20 21 22);[intros n e;apply under,here_rule|].
 openw 21 (quot(V 4)20 21 22);[apply(right _ _ (scale 6 20)),(right _ _(fits 20 4));hyp|].
 openw 22 (rem(V 4)20 21 22);[apply(right _ _(fits 21 4));hyp|].
 apply(have C _ (meet(bin Le Division.y(V 4))(no(bin Le(V 4)Division.y))));[inherited lowers|].
 apply(have C _ retained);[inherited protect|].
 intros n e;apply(ex_at C _ _ 10 _ (tm e Division.y)).
 apply conjunction_intro;[exact(lhs(under _ _ _ (here_rule _ _)))|].
 apply conjunction_intro;[exact(rhs(under _ _ _ (here_rule _ _)))|exact(here_rule _ _)].
Qed.
End WithMenu.
Print Assumptions spacing.
Print Assumptions deletion.
