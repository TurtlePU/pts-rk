(** Cancellation for the classifier's exact factors. If h divides c, then
    h*c*(a*a*(c/h))=(a*c)^2; this gives a signed unit modulo 1+a*c. *)
From Stdlib Require Import Setoid Morphisms Ring.
From Pi1Limits Require Export FiniteCostPackAlgebra.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition factor {M}(c i:@expr M):=(i+1)*c+1.
#[global] Instance factor_proper M:Proper(same ==> same ==> same)(@factor M).
Proof. intros a b e x y f;unfold factor;now setoid_rewrite e;setoid_rewrite f. Qed.
Definition divides {M}(d x:@expr M):=exists q,x==d*q.
#[global] Instance divides_proper M:Proper(same ==> same ==> iff)(@divides M).
Proof. intros a b e x y f;unfold divides;now setoid_rewrite e;setoid_rewrite f. Qed.

Section Factors.
Context {M:ea_rel_structure}(classic:forall P:Prop,~~P->P)(hm:er_model M).
Add Ring factors_semiring : (semiring classic hm).
Local Abbreviation E:=(@expr M).
Local Abbreviation le_trans:=(trans classic hm).
Lemma balance (d x a b:E) (pos:1<=d)(eq:d*a==x+d*b):divides d x.
Proof.
 assert(order:d*b<=d*a).
 { setoid_rewrite eq.
   setoid_replace (x+d*b) with (d*b+x) by ring. apply lower;assumption. }
 destruct(difference classic hm b a (proj1(reflect_times classic hm b a d pos)order))as [q diff].
 exists q. apply(cancel_add classic hm (d*b)).
 transitivity(x+d*b);[ring|]. transitivity(d*a);[symmetry;exact eq|].
 setoid_rewrite diff;ring.
Qed.
Lemma factor_pos (c i:E):1<=factor c i.
Proof. unfold factor;setoid_replace ((i+1)*c+1) with (1+(i+1)*c) by ring;apply lower;assumption. Qed.
Lemma factor_nonunit (c i:E)(pc:1<=c): ~ divides (factor c i) 1.
Proof.
 intros [q eq].
 destruct(discrete classic hm 0 q (zero_le classic hm q))as [z|qpos].
 - setoid_rewrite <-z in eq;ring_simplify in eq.
   apply(succ_not classic hm 0),(eqle classic hm),eq.
 - change (1<=q) in qpos.
   pose proof(mul_lower classic hm (factor c i) q qpos)as small;setoid_rewrite <-eq in small.
   assert(base:1<= (i+1)*c).
   { eapply le_trans;[|apply mul_lower;assumption].
     setoid_replace (i+1) with (1+i) by ring;apply lower;assumption. }
   assert(bad:unary 0%nat (@unit M)<=1).
   { setoid_rewrite (succ_plus hm (@unit M)). eapply le_trans;[|exact small].
     unfold factor.
     setoid_replace ((i+1)*c+1) with (1+(i+1)*c) by ring.
     now apply(proj2(le_add classic hm _ _ _)). }
   exact(succ_not classic hm 1 bad).
Qed.
Lemma insert_left (c i h u y:E)(period:c==h*u):
 divides (factor c i)(factor c (i+h)*y) -> divides(factor c i)y.
Proof.
 intros [q eq]. set(d:=factor c i);set(f:=factor c(i+h));set(K:=(i+1)*(i+1)*u).
 assert(identity:f*K + (d+d) == 1+d*(K+d)).
 { unfold f,d,K,factor;setoid_rewrite period;ring. }
 apply(balance d y (K*q+(y+y))((K+d)*y) (factor_pos _ _)).
 transitivity (K*(f*y)+(d+d)*y);[fold f d in eq;setoid_rewrite eq;ring|].
 transitivity ((f*K+(d+d))*y);[ring|]. setoid_rewrite identity;ring.
Qed.
Lemma insert_right (c i h u y:E)(period:c==h*u):
 divides (factor c(i+h))(factor c i*y) -> divides(factor c(i+h))y.
Proof.
 intros [q eq]. set(d:=factor c(i+h));set(f:=factor c i);set(a:=i+h+1);set(K:=a*a*u).
 assert(identity:d*(K+(1+1)) == 1+f*K+d*d).
 { unfold d,f,K,a,factor;setoid_rewrite period;ring. }
 apply(balance d y ((K+(1+1))*y)(K*q+d*y)(factor_pos _ _)).
 transitivity ((d*(K+(1+1)))*y);[ring|]. setoid_rewrite identity.
 transitivity(y+K*(f*y)+(d*d)*y);[ring|]. fold f d in eq;setoid_rewrite eq;ring.
Qed.
Lemma keep (d x f:E)(yes:divides d x):divides d(f*x).
Proof. destruct yes as [q eq];exists(f*q);setoid_rewrite eq;ring. Qed.

Definition common (L c:E):=1<=c /\ forall h,1<=h -> h<=L -> divides h c.
Theorem insert (L c x i j:E)(period:common L c)(si:i<=L)(sj:j<=L)(diff:~i==j):
 divides(factor c i)(factor c j*x) <-> divides(factor c i)x.
Proof.
 split;[|apply keep].
 destruct(le_total classic hm i j)as [ij|ji].
 - destruct(difference classic hm i j ij)as [h gap].
   assert(pos:1<=h).
   { destruct(discrete classic hm 0 h (zero_le classic hm h))as [z|pos];[|exact pos].
     exfalso;apply diff;transitivity(i+h);[setoid_rewrite <-z;ring|symmetry;exact gap]. }
   assert(fit:h<=L)by(eapply le_trans;[|exact sj];setoid_rewrite gap;
      setoid_replace (i+h) with (h+i) by ring;apply lower;assumption).
   destruct(proj2 period h pos fit)as [u hu];setoid_rewrite gap;apply(insert_left _ _ _ u _ hu).
 - destruct(difference classic hm j i ji)as [h gap].
   assert(pos:1<=h).
   { destruct(discrete classic hm 0 h (zero_le classic hm h))as [z|pos];[|exact pos].
     exfalso;apply diff;transitivity(j+h);[exact gap|setoid_rewrite <-z;ring]. }
   assert(fit:h<=L)by(eapply le_trans;[|exact si];setoid_rewrite gap;
      setoid_replace (j+h) with (h+j) by ring;apply lower;assumption).
   destruct(proj2 period h pos fit)as [u hu];setoid_rewrite gap;apply(insert_right _ _ _ u _ hu).
Qed.
End Factors.
Print Assumptions insert.
