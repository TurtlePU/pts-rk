(** Two bounded inductions build a common multiple and a selected product.
    The second induction specifies all covered and all still-unwritten
    addresses. This permits testing the next address before multiplying. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Pi1Limits Require Export FiniteCostPackFactors FiniteCostPackInduction.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition dbound d p:=some p(equal(ren_term S p)(mul(ren_term S d)(Var 0))).
Definition initial_test:=
 implies (order(Var 0)(Var 1))
 (some(exp2(mul(Var 0)(Var 1)))
   (both(order one(Var 0))
    (every(Var 1)(implies(order one(Var 0))(dbound(Var 0)(Var 1)))))).
Definition t_factor c i:=add(mul(add i one)c)one.

Section Product.
Context {M:ea_rel_structure}(classic:forall P:Prop,~~P->P)(hm:er_model M).
Add Ring product_semiring : (semiring classic hm).
Local Abbreviation E:=(@expr M).
Local Abbreviation le_trans:=(trans classic hm).
Local Abbreviation next:=(@unary M 0%nat).
Lemma upto (a b:E):a<=next b -> a<=b \/ a==next b.
Proof. transfer hm [a;b];apply ent_order_successor;assumption. Qed.
Lemma next_ge (a:E):a<=next a.
Proof. setoid_rewrite(succ_plus hm a);apply lower;assumption. Qed.
Lemma next_pos (a:E):1<=next a.
Proof. setoid_rewrite(succ_plus hm a);setoid_replace (a+1) with (1+a) by ring;apply lower;assumption. Qed.
Lemma grow (n F x y:E)(ok:x<=power(n*F))(factor_fit:y<=power F):
 y*x <= power(next n * F).
Proof.
 setoid_rewrite(succ_plus hm n).
 setoid_replace ((n+1)*F) with (n*F+F) by ring.
 setoid_rewrite(exp_add classic hm). eapply le_trans;[apply le_times;try assumption;exact factor_fit|].
 setoid_replace(power F*x) with (x*power F) by ring.
 apply le_times;assumption.
Qed.
Lemma bounded_div (d x:E)(pos:1<=d):
 (exists q,q<=x /\ x==d*q) <-> divides d x.
Proof.
 split;[intros [q [_ eq]];exists q;exact eq|].
 intros [q eq];exists q;split;[|exact eq]. setoid_rewrite eq.
 setoid_replace (d*q) with (q*d) by ring;apply mul_lower;assumption.
Qed.
Theorem period (L:E):exists c,c<=power(L*L) /\ common L c.
Proof.
 set(P:=fun n:E=>n<=L -> exists c,c<=power(n*L) /\ common n c).
 assert(all:forall n,P n).
 { apply(induction classic hm initial_test [L] P).
   - reflexivity.
   - intros n;change ((n<=L -> exists c,c<=power(n*L) /\ 1<=c /\
       forall d,d<=n -> 1<=d -> exists q,q<=c /\ c==d*q) <-> P n).
     unfold P,common;split;intros ih hit;destruct(ih hit)as [c [fit [pos cover]]];
       exists c;split;[exact fit| |exact fit|];split;try assumption.
     + intros d dp dn;apply(proj1(bounded_div d c dp));auto.
     + intros d dn dp;apply(proj2(bounded_div d c dp));auto.
   - intros _;exists 1;split.
     + setoid_replace (0*L) with (@nil_value M) by ring;setoid_rewrite(exp_zero hm);apply refl;assumption.
     + split;[apply refl;assumption|]. intros h pos hz;exfalso.
       exact(succ_not classic hm 0 (le_trans _ _ _ pos hz)).
   - intros n prev bound;destruct(prev(le_trans _ _ _ (next_ge n)bound))as [c [fit [pos cover]]].
     exists(next n*c);split.
     + apply grow;[exact fit|]. eapply le_trans;[exact bound|].
       exact(le_trans _ _ _ (next_ge L)(exp_index classic hm L)).
     + split.
       * exact(le_trans _ _ _ (next_pos n)(mul_lower classic hm _ _ pos)).
       * intros d dp dn;destruct(upto d n dn)as [old|eq].
         -- apply(keep classic hm d c(next n)),cover;assumption.
         -- exists c;now setoid_rewrite eq. }
 apply(all L),refl;assumption.
Qed.
Lemma successor_order (a b:E):next a<=next b <-> a<=b.
Proof. transfer hm [a;b];apply ent_successor_order;assumption. Qed.
Lemma factor_order (c i j:E)(ij:i<=j):factor c i<=factor c j.
Proof.
 unfold factor. setoid_replace ((i+1)*c+1) with (1+(1+i)*c) by ring.
 setoid_replace ((j+1)*c+1) with (1+(1+j)*c) by ring.
 apply(proj2(le_add classic hm _ _ _)),le_times;try assumption.
 apply(proj2(le_add classic hm _ _ _)),ij.
Qed.
Definition payload_test:=
 implies(order(Var 0)(succ(Var 1)))
 (some(exp2(mul(Var 0)(t_factor(Var 2)(Var 1))))
   (every(Var 2)(equiv(dbound(t_factor(Var 4)(Var 0))(Var 1))
     (both(order(succ(Var 0))(Var 2))(bit(Var 0)(Var 5)))))).
Definition covered (L c bits n x:E) := forall i,i<=L ->
 (divides(factor c i)x <-> next i<=n /\ member i bits).
Lemma member_congr (i j b:E)(eq:i==j):member i b <-> member j b.
Proof. unfold member,same in *;now setoid_rewrite eq. Qed.
Theorem payload (L c bits:E)(paid:common L c):
 exists x,x<=power(next L * factor c L) /\
 forall i,i<=L -> (divides(factor c i)x <-> member i bits).
Proof.
 set(P:=fun n:E=>n<=next L -> exists x,x<=power(n*factor c L) /\ covered L c bits n x).
 assert(all:forall n,P n).
 { apply(induction classic hm payload_test [L;c;bits] P).
   - reflexivity.
   - intros n;change ((n<=next L -> exists x,x<=power(n*factor c L) /\
       forall i,i<=L -> ((exists q,q<=x /\ x==factor c i*q) <-> next i<=n /\ member i bits)) <-> P n).
     unfold P,covered;split;intros ih hit;destruct(ih hit)as [x [fit rows]];
       exists x;split;[exact fit| |exact fit|];intros i si;specialize(rows i si);
       now rewrite(bounded_div _ _ (factor_pos classic hm c i)) in *.
   - intros _;exists 1;split.
     + setoid_replace (0*factor c L) with (@nil_value M) by ring;
       setoid_rewrite(exp_zero hm);apply refl;assumption.
     + intros i si;split;[intro bad;exfalso;exact(factor_nonunit classic hm c i (proj1 paid)bad)|].
       intros [bad _];exfalso;exact(succ_not classic hm i
          (le_trans _ _ _ bad(zero_le classic hm i))).
   - intros n prev bound;pose proof(proj1(successor_order n L)bound)as inside.
     destruct(prev(le_trans _ _ _ (next_ge n)bound))as [x [fit rows]].
     destruct(classic (member n bits \/ ~member n bits) ltac:(tauto))as [yes|no].
     + exists(factor c n*x);split.
       * apply grow;[exact fit|]. eapply le_trans;[exact(factor_order c n L inside)|].
         eapply le_trans;[apply next_ge|apply exp_index;assumption].
       * intros i si;rewrite successor_order.
         destruct(classic (i==n \/ ~i==n) ltac:(tauto))as [eq|diff].
         -- split;[intro;split;[apply eqle;assumption|apply(proj2(member_congr i n bits eq)),yes]|].
            intros _;exists x;now setoid_rewrite eq.
         -- rewrite(insert classic hm L c x i n paid si inside diff),(rows i si).
            split;intros [small truth];split;try assumption.
            ++ exact(le_trans _ _ _ (next_ge i)small).
            ++ destruct(discrete classic hm i n small);tauto.
     + exists x;split.
       * eapply le_trans;[exact fit|apply exp_mon;try assumption;apply le_times;try assumption;apply next_ge].
       * intros i si;rewrite(rows i si),successor_order. split;intros [small truth];split;try assumption.
         -- exact(le_trans _ _ _ (next_ge i)small).
         -- destruct(discrete classic hm i n small)as [eq|enough];[|exact enough].
            exfalso;apply no,(proj1(member_congr i n bits eq)),truth. }
 destruct(all(next L)(refl classic hm _))as [x [fit rows]];exists x;split;[exact fit|].
 intros i si;rewrite(rows i si),successor_order;tauto.
Qed.
End Product.
Print Assumptions period.
Print Assumptions payload.
