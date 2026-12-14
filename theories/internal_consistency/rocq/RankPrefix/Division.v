(** Remove one unit of a divisor from an odd quotient block. At every
    other scale related by an even multiple, an odd block stays odd.
    No table, exponent, set code or induction schema occurs in the law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From RankSep Require Import Rules Interval.
Import FirstOrder FunctionalSyntax ListNotations.

Definition even_nat q p := (q+q)*p.
Definition odd_nat q p t := S(q+q)*p+t.
Definition lower q p t := even_nat q p+t.
Lemma preserve q p r o v t d (rp:r<p)(tv:t<v)
 (same:odd_nat q p r=odd_nat o v t)(multiple:p=even_nat d v \/ v=even_nat d p):
 exists l u, v<=lower q p r /\ l<=lower q p r /\ u<=lower q p r /\ u<v /\ lower q p r=odd_nat l v u.
Proof.
 unfold lower,even_nat,odd_nat in *. destruct multiple as [small|big].
 - assert(d<=o).
   { destruct(Nat.le_gt_cases d o);auto. destruct q;cbn in same;nia. }
   exists(o-d),t. assert(eq:(q+q)*p+r=S((o-d)+(o-d))*v+t)by nia.
   rewrite eq;repeat split;nia.
 - assert(t>=p).
   { destruct(Nat.lt_ge_cases t p)as [sm|ok];[|lia].
     rewrite big in same.
     set(k:=S(o+o)*(d+d)).
     assert(same':S(q+q)*p+r=k*p+t)by(unfold k;nia).
     destruct(Nat.lt_trichotomy(S(q+q))k)as[H|[H|H]];try nia.
     }
   exists o,(t-p). assert(eq:(q+q)*p+r=S(o+o)*v+(t-p))by nia.
   rewrite eq;repeat split;nia.
Qed.

Definition x:=V 4. Definition p:=V 20. Definition q:=V 21. Definition r:=V 22.
Definition v:=V 23. Definition o:=V 24. Definition t:=V 25. Definition d:=V 26.
Definition y:=Plus(evenpart q p)r.
Definition odd_block a h l u:=meet(bin Le(Next u)h)(bin Id a(oddpart l h u)).
Definition selected:=odd_block x p q r.
Definition related:=union(bin Id p(evenpart d v))(bin Id v(evenpart d p)).
Definition recovered:=meet(bin Le v y)(witness 27 y(witness 28 y(odd_block y v(V 27)(V 28)))).
Definition decrease:=bind [4;20;21;22](imp selected(meet(bin Le y x)(no(bin Le x y)))).
Definition remainder:=bind [4;20;21;22;23;24;25;26]
 (imp selected(imp(odd_block x v o t)(imp related recovered))).
Definition laws:=meet decrease remainder.

Lemma standard C w:Interval.proves C w laws.
Proof.
 intros n G;apply conjunction_intro.
 - unfold decrease;apply ground_slots;[simpl;intuition congruence|intros u fit same m J].
   apply implication_intro.
   destruct(Nat.lt_ge_cases(u 22)(u 20));[|apply source_ex_falso;eapply implication_elim;[apply(le_no u (Next r)p);cbn;lia|eapply conjunction_left;apply here_rule]].
   destruct(Nat.eq_dec(u 4)(odd_nat(u 21)(u 20)(u 22)))as[E|E];[|apply source_ex_falso;eapply implication_elim;[apply(eq_no u x(oddpart q p r));exact E|eapply conjunction_right;apply here_rule]].
   apply conjunction_intro;[apply(le_yes u y x)|apply(le_no u x y)];cbn [value y q p r x evenpart twice];unfold odd_nat in E;nia.
 - unfold remainder;apply ground_slots;[simpl;intuition congruence|intros u fit same m J].
   apply implication_intro,implication_intro,implication_intro.
   destruct(Nat.lt_ge_cases(u 22)(u 20));[|apply source_ex_falso;eapply implication_elim;[apply(le_no u (Next r)p);cbn;lia|eapply conjunction_left;apply under,under,here_rule]].
   destruct(Nat.lt_ge_cases(u 25)(u 23));[|apply source_ex_falso;eapply implication_elim;[apply(le_no u (Next t)v);cbn;lia|eapply conjunction_left;apply under,here_rule]].
   destruct(Nat.eq_dec(u 4)(odd_nat(u 21)(u 20)(u 22)))as[E|E];[|apply source_ex_falso;eapply implication_elim;[apply(eq_no u x(oddpart q p r));exact E|eapply conjunction_right;apply under,under,here_rule]].
   destruct(Nat.eq_dec(u 4)(odd_nat(u 24)(u 23)(u 25)))as[F|F];[|apply source_ex_falso;eapply implication_elim;[apply(eq_no u x(oddpart o v t));exact F|eapply conjunction_right;apply under,here_rule]].
   assert(go:u 20=even_nat (u 26)(u 23) \/ u 23=even_nat(u 26)(u 20) ->
      forall K,derives K(read C(@names m u)recovered)).
   { intros rel K;destruct(preserve (u 21)(u 20)(u 22)(u 24)(u 23)(u 25)(u 26) ltac:(lia) ltac:(lia) ltac:(congruence) rel)as[l [s [V0 [L [S0 [T Eq]]]]]].
     apply conjunction_intro;[exact(le_yes u v y V0 _ _)|].
     apply(ex_at C _ _ 27 _ (numeral l)),conjunction_intro;[exact(le_yes (set u 27 l)(V 27)y L _ _)|].
     apply(ex_at C _ _ 28 _ (numeral s)),conjunction_intro;[exact(le_yes(set(set u 27 l)28 s)(V 28)y S0 _ _)|].
     apply conjunction_intro;[exact(le_yes(set(set u 27 l)28 s)(Next(V 28))v T _ _)|exact(eq_yes(set(set u 27 l)28 s)y(oddpart(V 27)v(V 28))Eq _ _)]. }
   eapply disjunction_elim;[apply here_rule| |].
   + destruct(Nat.eq_dec(u 20)(even_nat(u 26)(u 23)))as[ok|bad];[apply go;auto|].
     apply source_ex_falso;eapply implication_elim;[apply(eq_no u p(evenpart d v));exact bad|apply here_rule].
   + destruct(Nat.eq_dec(u 23)(even_nat(u 26)(u 20)))as[ok|bad];[apply go;auto|].
     apply source_ex_falso;eapply implication_elim;[apply(eq_no u v(evenpart d p));exact bad|apply here_rule].
Qed.
Print Assumptions preserve.
Print Assumptions standard.
