(** Register formulas expand into the original scoped R syntax. The extra unary
    predicate is a parameter so the same set deductions can use either domain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From GenRule Require Rule.
From ModelChoice Require Virtual.
From UniformTest Require Order.
From HierarchyTest Require Graphs Language.
From RankCut Require Arithmetic Kernel.
From RankExt Require Gate.
Import FirstOrder FunctionalSyntax ListNotations.
Inductive symbol := Id | Le | Lt | Power | Bit | Band | Coordinate | Old | Name | K | Extra | Edge.
Definition evaluate C {n} op (a b c d:term n):formula n := match op with
| Id=>equal a b | Le=>less_equal a b | Lt=>Order.member a b | Power=>Arithmetic.power a b
| Bit=>Graphs.bit a b | Band=>Graphs.band a b | Coordinate=>Arithmetic.coordinate a b
| Old=>Arithmetic.name a b | Name=>Gate.name a b | K=>Arithmetic.K a | Extra=>Virtual.test C a
| Edge=>Graphs.member a b c d end.
Inductive form := atom(op:symbol)(a b c d:expr) | bot | imp(P Q:form) | meet(P Q:form)
 | union(P Q:form) | all(i:nat)(P:form) | ex(i:nat)(P:form).
Definition bin op a b:=atom op a b (N 0)(N 0).
Definition unary op a:=bin op a(N 0).
Definition no P:=imp P bot.
Definition andH P Q:=no(imp P(no Q)).
Definition iffH P Q:=andH(imp P Q)(imp Q P).
Definition v:=V.
Definition cap:=V 32.
Definition bounded i b p:=all i(imp(bin Le(V i)b)p).
Definition witness i b p:=ex i(meet(bin Le(V i)b)p).
Fixpoint read C {n}(e:nat->term n)p:formula n:=match p with
|atom op a b c d=>evaluate C op(tm e a)(tm e b)(tm e c)(tm e d)
|bot=>falsity|imp A B=>implication(read C e A)(read C e B)
|meet A B=>conjunction(read C e A)(read C e B)
|union A B=>disjunction(read C e A)(read C e B)
|all i A=>universal(read C(up e i)A)|ex i A=>existential(read C(up e i)A)end.
Lemma natural C {n m}(f:Fin n->term m)p (e:nat->term n) z (align:forall i,tsubst f(e i)=z i):
 fsubst f(read C e p)=read C z p.
Proof. revert n m f e z align;induction p;intros;cbn [read fsubst];try reflexivity.
 - destruct op;cbn [evaluate fsubst];rewrite ?Arithmetic.power_sub,?Language.bit_sub,?Language.band_sub,
   ?Arithmetic.coordinate_sub,?Arithmetic.name_sub,?Gate.name_sub,?Arithmetic.K_sub,?Virtual.test_sub,?Language.edge_sub,?Arithmetic.lt_sub;
   repeat rewrite (tm_sub f e z _ align);reflexivity.
 - f_equal;[apply IHp1|apply IHp2];assumption.
 - f_equal;[apply IHp1|apply IHp2];assumption.
 - f_equal;[apply IHp1|apply IHp2];assumption.
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,align].
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,align].
Qed.
Fixpoint free i p:=match p with atom op a b c d=>Cut.in_term i a||Cut.in_term i b||Cut.in_term i c||Cut.in_term i d
 |bot=>false|imp a b|meet a b|union a b=>free i a||free i b
 |all j a|ex j a=>negb(i=?j)&&free i a end.
Lemma agree C {n} p(e z:nat->term n)(ok:forall j,free j p=true->e j=z j):read C e p=read C z p.
Proof. revert n e z ok;induction p;intros;cbn [read];try reflexivity.
 - f_equal;apply Cut.tm_free;intros;apply ok;cbn [free];repeat rewrite Bool.orb_true_iff;tauto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply Bool.orb_true_iff;auto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply Bool.orb_true_iff;auto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply Bool.orb_true_iff;auto.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
Qed.
Lemma raised C {n m} f p (e:nat->term n)(z:nat->term m)(align:forall i,trename f(e i)=z i):
 frename f(read C e p)=read C z p.
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j))));
 apply natural;intro j;rewrite <-(align j);apply Rule.variable_terms;reflexivity. Qed.
Lemma instance C {n} e i p(t:term n):instantiate(read C(up e i)p)t=read C(set e i t)p.
Proof. unfold instantiate;apply natural;intro j;unfold up,set;destruct(j=?i);auto using instance_shift_term. Qed.
Definition seq C H p:=forall n e,@derives n(map(read C e)H)(read C e p).
Lemma mem C H p(InH:In p H):seq C H p.
Proof. intros n e;apply hypothesis,in_map,InH. Qed.
Lemma introA C H p q:seq C(p::H)q->seq C H(imp p q).
Proof. intros d n e;apply implication_intro,d. Qed.
Lemma useA C H p q:seq C H(imp p q)->seq C H p->seq C H q.
Proof. intros d z n e;exact(implication_elim _ _ _ _ (d n e)(z n e)). Qed.
Lemma have C H p q:seq C H p->seq C(p::H)q->seq C H q.
Proof. intros d z;eapply useA;[apply introA,z|exact d]. Qed.
Lemma upctx C H i (fresh:existsb(free i)H=false) {n}(e:nat->term n):
 map(read C(up e i))H=map(frename fsucc)(map(read C e)H).
Proof. rewrite map_map;apply map_ext_in;intros a ha.
 rewrite raised with(z:=fun j=>trename fsucc(e j)) by reflexivity.
 apply agree;intros j hit;unfold up,set;destruct(Nat.eqb_spec j i);auto;subst.
 exfalso;assert(existsb(free i)H=true)by(apply existsb_exists;exists a;auto);congruence. Qed.
Lemma gen C H i p(ne:existsb(free i)H=false):seq C H p->seq C H(all i p).
Proof. intros d n e;apply universal_intro;rewrite <-(upctx C H i ne);apply d. Qed.
Lemma all_at C {n} G (e:nat->term n)i p t(d:derives G(read C e(all i p))):derives G(read C(set e i t)p).
Proof. rewrite <-instance;exact(universal_elim _ _ _ t d). Qed.
Lemma ex_at C {n} G (e:nat->term n)i p t(d:derives G(read C(set e i t)p)):derives G(read C e(ex i p)).
Proof. apply(existential_intro _ _ _ t);rewrite instance;exact d. Qed.
Lemma self C {n}(e:nat->term n)i p:read C(set e i(e i))p=read C e p.
Proof. apply agree;intros j _;unfold set;destruct(Nat.eqb_spec j i);subst;reflexivity. Qed.
Lemma take C H i p:seq C H(all i p)->seq C H p.
Proof. intros d n e;rewrite <-(self C e i p);apply all_at,d. Qed.
Lemma give C H i p:seq C H p->seq C H(ex i p).
Proof. intros d n e;apply(ex_at C _ e i p(e i));rewrite self;apply d. Qed.
Lemma open_at C H i p q (ne:existsb(free i)(q::H)=false):seq C H(ex i p)->seq C(p::H)q->seq C H q.
Proof. intros d use n e;eapply existential_elim;[apply d|]. cbn in ne;apply orb_false_iff in ne as[nq nh].
 rewrite <-(upctx C H i nh),raised with(z:=fun j=>trename fsucc(e j)) by reflexivity.
 erewrite (agree C q _ (up e i));[exact(use _ (up e i))|intros j hit;unfold up,set;
 destruct(Nat.eqb_spec j i);subst;congruence]. Qed.
Ltac hyp:=apply mem;repeat first[left;reflexivity|right].
Ltac intro_all:=apply gen;[reflexivity|].
Ltac assume:=apply introA.
