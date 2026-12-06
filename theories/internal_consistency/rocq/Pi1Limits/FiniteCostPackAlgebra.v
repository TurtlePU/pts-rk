(** Expressions with carrier parameters let us use the semiring laws while
    leaving every model operation relational. A finite list of expressions
    has a simultaneous valuation without a choice function on the carrier. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring Ring_theory Lia.
From Hw Require Export Syntax Theories ArithmeticGraphs TraceFormulas
 EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
 EANativeModelLaws EANativeExponent EANativeMultiplication EANativeOrder EANativeInduction EANativeAddition EANativeAdditionOrder
 EANativeTermAlgebra EANativeTermOrder EANativeCodingAlgebra EANativeCodingSyntax
 EANativeEvalTactics EANativeDivision.
Import ListNotations.
Unset Implicit Arguments.

Section Expressions.
Context {M:ea_rel_structure}.
Inductive expr :=
| lit (v:er_carrier M) | nil_value | unary (f:nat)(x:expr) | binary (f:nat)(x y:expr).
Definition unit:=unary 0 nil_value.
Definition plus:=binary 0.
Definition times:=binary 1.
Definition power:=unary 1.
Fixpoint eval x v := match x with
 | lit u=>er_equality M u v | nil_value=>er_zero M v
 | unary f a=>exists u, eval a u /\ er_unary M f u v
 | binary f a b=>exists u w, eval a u /\ eval b w /\ er_binary M f u w v end.
Definition same a b:=forall v,eval a v <-> eval b v.
Definition below a b:=exists x y,eval a x /\ eval b y /\ er_order M x y.

Context (hm:er_model M).
Let A:=er_model_algebra M hm.
Lemma total a : exists v,eval a v.
Proof.
 induction a as [x| |f a [u hu]|f a [u hu] b [v hv]].
 - exists x;apply er_eq_refl,A.
 - apply er_zero_total,A.
 - destruct(er_unary_total M A f u)as [y e];exists y,u;auto.
 - destruct(er_binary_total M A f u v)as [y e];exists y,u,v;auto.
Qed.
Lemma proper a x y (eq:er_equality M x y):eval a x <-> eval a y.
Proof.
 destruct a as [v| |f t|f t u];cbn [eval].
 - split;intro h;eapply er_eq_trans;[exact A|exact h|exact eq|exact A|exact h|now apply(er_eq_sym M A)].
 - now apply(er_zero_proper M A).
 - split;intros [i [hi h]];exists i;split;[exact hi| |exact hi|];
   eapply (er_unary_proper M A f i i x y (er_eq_refl M A i)eq);exact h.
 - split;intros [i [j [hi [hj h]]]];exists i,j;split;[exact hi| |exact hi|];
   split;try assumption;eapply(er_binary_proper M A f i i j j x y (er_eq_refl M A i)(er_eq_refl M A j)eq);exact h.
Qed.
Lemma unique a : forall x y, eval a x -> eval a y -> er_equality M x y.
Proof.
 induction a as [z| |f a ih|f a ih b jh];intros x y u v.
 - exact(er_eq_trans M A _ _ _ (er_eq_sym M A _ _ u)v).
 - exact(er_zero_unique M A _ _ u v).
 - destruct u as [i [hi hx]],v as [j [hj hy]].
   apply(er_unary_unique M A f j x y);[|exact hy].
   exact(proj1(er_unary_proper M A f i j x x (ih i j hi hj)(er_eq_refl M A x))hx).
 - destruct u as [i [j [hi [hj hx]]]],v as [m [n [hm' [hn hy]]]].
   apply(er_binary_unique M A f m n x y);[|exact hy].
   exact(proj1(er_binary_proper M A f i m j n x x (ih _ _ hi hm')(jh _ _ hj hn)(er_eq_refl M A x))hx).
Qed.
Lemma values a b x y (hx:eval a x)(hy:eval b y):
 same a b <-> er_equality M x y.
Proof.
 split;[intro e;exact(unique b _ _ (proj1(e x)hx)hy)|].
 intros e v;split;intro h.
 - apply(proj1(proper b y v (er_eq_trans M A _ _ _ (er_eq_sym M A _ _ e)(unique a _ _ hx h)))),hy.
 - apply(proj1(proper a x v (er_eq_trans M A _ _ _ e(unique b _ _ hy h)))),hx.
Qed.
Lemma orders a b x y (hx:eval a x)(hy:eval b y):
 below a b <-> er_order M x y.
Proof.
 split;[intros [u [v [hu [hv uv]]]];exact(proj1(er_order_proper M A u x v y
    (unique a _ _ hu hx)(unique b _ _ hv hy))uv)|intro xy;exists x,y;auto].
Qed.
End Expressions.

#[global] Instance same_setoid M : Equivalence (@same M).
Proof. constructor;unfold Reflexive,Symmetric,Transitive,same;firstorder. Qed.
#[global] Instance binary_proper M f:Proper(same ==> same ==> same)(@binary M f).
Proof. intros a b eq c d eq' v;unfold same in *;cbn [eval];setoid_rewrite eq;setoid_rewrite eq';reflexivity. Qed.
#[global] Instance unary_proper M f:Proper(same ==> same)(@unary M f).
Proof. intros a b eq v;unfold same in *;cbn [eval];setoid_rewrite eq;reflexivity. Qed.
#[global] Instance plus_proper M:Proper(same ==> same ==> same)(@plus M):=binary_proper M 0.
#[global] Instance times_proper M:Proper(same ==> same ==> same)(@times M):=binary_proper M 1.
#[global] Instance power_proper M:Proper(same ==> same)(@power M):=unary_proper M 1.
#[global] Instance below_proper M:Proper(same ==> same ==> iff)(@below M).
Proof. intros a b eq c d eq';unfold same in *;unfold below;setoid_rewrite eq;setoid_rewrite eq';reflexivity. Qed.

Fixpoint interpret {M} (args:nat->@expr M) t :=
 match t with Var i=>args i|Fn0 _=>nil_value|Fn1 f t=>unary f(interpret args t)
 |Fn2 f t u=>binary f(interpret args t)(interpret args u) end.
Section Transfer.
Context {M:ea_rel_structure}(hm:er_model M).
Let A:=er_model_algebra M hm.
Lemma interpretation args rho (match_args:forall i,eval(args i)(rho i)) t v:
 eval(interpret args t)v <-> er_term_denote M rho t v.
Proof.
 revert v;induction t;intro v;cbn [interpret eval er_term_denote].
 - split;[apply unique with(hm:=hm);apply match_args|intro e;apply(proj1(proper hm _ _ _ e)),match_args].
 - reflexivity.
 - setoid_rewrite IHt;reflexivity.
 - setoid_rewrite IHt1;setoid_rewrite IHt2;reflexivity.
Qed.
Definition environment (xs:list (@expr M)) i:=nth i xs (lit(er_default M)).
Lemma assignment xs:exists rho:er_valuation M,forall i,eval(environment xs i)(rho i).
Proof.
 induction xs as [|x xs [rho fits]].
 - exists(fun _=>er_default M);intros [|i];apply er_eq_refl,A.
 - destruct(total hm x)as [a ha];exists(er_extend M a rho);intros [|i];[exact ha|apply fits].
Qed.
Lemma truth_eq xs rho (ok:forall i,eval(environment xs i)(rho i)) t u:
 same(interpret(environment xs)t)(interpret(environment xs)u) <-> ent_equal M A rho t u.
Proof.
 destruct(er_term_total M A rho t)as [x hx],(er_term_total M A rho u)as [y hy].
 rewrite(values hm _ _ x y (proj2(interpretation _ _ ok _ x)hx)(proj2(interpretation _ _ ok _ y)hy)).
 symmetry;apply er_eq_values;assumption.
Qed.
Lemma truth_le xs rho (ok:forall i,eval(environment xs i)(rho i)) t u:
 below(interpret(environment xs)t)(interpret(environment xs)u) <-> ent_order M A rho t u.
Proof.
 destruct(er_term_total M A rho t)as [x hx],(er_term_total M A rho u)as [y hy].
 rewrite(orders hm _ _ x y (proj2(interpretation _ _ ok _ x)hx)(proj2(interpretation _ _ ok _ y)hy)).
 symmetry;apply er_le_values;assumption.
Qed.
End Transfer.

Declare Scope pack_scope.
Delimit Scope pack_scope with pack.
Infix "==" := same (at level 70) : pack_scope.
Infix "<=" := below : pack_scope.
Infix "+" := plus : pack_scope.
Infix "*" := times : pack_scope.
Notation "0" := nil_value : pack_scope.
Notation "1" := unit : pack_scope.
Open Scope pack_scope.

Ltac slot xs x i :=
 lazymatch xs with
 | x :: _ => constr:(Var i)
 | _ :: ?ys => slot ys x (S i)
 end.
Ltac quoted xs x :=
 lazymatch x with
 | nil_value => constr:(zero)
 | unit => constr:(one)
 | plus ?a ?b => let t:=quoted xs a in let u:=quoted xs b in constr:(add t u)
 | times ?a ?b => let t:=quoted xs a in let u:=quoted xs b in constr:(mul t u)
 | power ?a => let t:=quoted xs a in constr:(exp2 t)
 | unary 0%nat ?a => let t:=quoted xs a in constr:(succ t)
 | _ => slot xs x 0%nat
 end.
Ltac transfer hm xs :=
 let rho:=fresh "rho" in let ok:=fresh "args" in
 destruct(assignment hm xs)as [rho ok];
 repeat lazymatch goal with
 | |- context [same ?a ?b] => let t:=quoted xs a in let u:=quoted xs b in
   rewrite (truth_eq hm xs rho ok t u)
 | |- context [below ?a ?b] => let t:=quoted xs a in let u:=quoted xs b in
   rewrite (truth_le hm xs rho ok t u)
 end.

Section Arithmetic.
Context {M:ea_rel_structure}(classic:forall P:Prop,~~P->P)(hm:er_model M).
Let A:=er_model_algebra M hm.
Theorem semiring:semi_ring_theory (@nil_value M) unit plus times same.
Proof.
 constructor;intros.
 all: repeat match goal with
 | x:expr, y:expr,z:expr |- _ => transfer hm [x;y;z];solve[apply ent_semiring_theory;assumption|ring]
 | x:expr,y:expr |- _ => transfer hm [x;y];solve[apply ent_semiring_theory;assumption|ring]
 | x:expr |- _ => transfer hm [x];solve[apply ent_semiring_theory;assumption|ring]
 end.
Qed.
Lemma refl (a:@expr M) : a<=a.
Proof. transfer hm [a];apply ent_order_reflexive;assumption. Qed.
Lemma trans (a b c:@expr M) : a<=b -> b<=c -> a<=c.
Proof. transfer hm [a;b;c];apply ent_order_transitive;assumption. Qed.
Lemma le_total (a b:@expr M) : a<=b \/ b<=a.
Proof. transfer hm [a;b];apply ent_order_total;assumption. Qed.
Lemma antisym (a b:@expr M) : a<=b -> b<=a -> a==b.
Proof. transfer hm [a;b];apply ent_order_antisymmetric;assumption. Qed.
Lemma eqle (a b:@expr M) : a==b -> a<=b.
Proof. transfer hm [a;b];apply ent_equal_order;assumption. Qed.
Lemma succ_plus (a:@expr M) : unary 0%nat a == a+1.
Proof. transfer hm [a];apply ent_successor_as_add_one;assumption. Qed.
Lemma succ_not (a:@expr M) : ~ unary 0%nat a<=a.
Proof. transfer hm [a];apply ent_successor_strict;assumption. Qed.
Lemma discrete (a b:@expr M) : a<=b -> a==b \/ unary 0%nat a<=b.
Proof. transfer hm [a;b];apply ent_order_discrete;assumption. Qed.
Lemma lower (a b:@expr M) : a<=a+b.
Proof. transfer hm [a;b];apply ent_add_lower_left;assumption. Qed.
Lemma le_add (a b c:@expr M) : c+a<=c+b <-> a<=b.
Proof. transfer hm [a;b;c];apply ent_add_order_left;assumption. Qed.
Lemma cancel_add (a b c:@expr M) : a+b==a+c -> b==c.
Proof. transfer hm [a;b;c];apply ent_add_cancel_left;assumption. Qed.
Lemma le_times (a b c:@expr M) : a<=b -> a*c<=b*c.
Proof. transfer hm [a;b;c];apply ent_mul_monotone_right;assumption. Qed.
Lemma reflect_times (a b c:@expr M) : 1<=c -> (c*a<=c*b <-> a<=b).
Proof. transfer hm [a;b;c];apply ent_mul_order_left;assumption. Qed.
Lemma mul_lower (a b:@expr M) : 1<=b -> a<=a*b.
Proof. transfer hm [a;b];apply ent_mul_self_lower;assumption. Qed.
Lemma exp_add (a b:@expr M) : power(a+b)==power a*power b.
Proof. transfer hm [a;b];apply ent_exp_add;assumption. Qed.
Lemma exp_mon (a b:@expr M) : a<=b -> power a<=power b.
Proof. transfer hm [a;b];apply ent_exp_monotone;assumption. Qed.
Lemma exp_positive (a:@expr M) : 1<=power a.
Proof. transfer hm [a];apply ent_exp_positive;assumption. Qed.
Lemma exp_index (a:@expr M) : unary 0%nat a<=power a.
Proof. transfer hm [a];apply EANativeExponent.ent_exp_index_successor;assumption. Qed.
Lemma zero_le (a:@expr M):0<=a.
Proof. destruct(total hm a)as [x hx],(er_zero_total M A)as [z hz].
 exists z,x;auto using (ean_zero_le M classic hm). Qed.
Lemma exp_zero:power (@nil_value M)==1.
Proof. transfer hm [@nil_value M];apply ent_exp_zero;assumption. Qed.
Lemma times_comm (a b:@expr M):a*b==b*a.
Proof. transfer hm [a;b];apply ent_mul_commutative;assumption. Qed.
Lemma difference (a b:@expr M)(leq:a<=b):exists d,b==a+d.
Proof.
 destruct leq as [x [y [hx [hy leq]]]].
 destruct(ean_add_interval M classic hm x y leq)as [z hz].
 assert(sum:eval(a+lit z)y) by (exists x,z;split;[exact hx|split;[apply er_eq_refl,A|exact hz]]).
 exists(lit z);apply(proj2(values hm _ _ _ _ hy sum)),er_eq_refl,A.
Qed.
End Arithmetic.
Print Assumptions semiring.
