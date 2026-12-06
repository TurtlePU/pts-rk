From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Observer.
From DirectConstructiveWindow Require Import Reading Cover.
Import E.
Section Bounded.
Variable R:Prop.
Definition reflects v a b := (holds v a <-> b=true) /\ (truth R v a <-> bit R b).
Lemma list_bits n (P:nat->bool->Prop) (supply:forall i,exists b,P i b) :
 exists f,forall i,i<=n->P i(f i).
Proof.
 induction n as [|n [f good]].
 - destruct(supply 0)as [b ok];exists(fun _=>b);intros i h;now replace i with 0 by lia.
 - destruct(supply(S n))as [b ok];exists(fun i=>if Nat.eq_dec i(S n)then b else f i).
   intros i fit;destruct(Nat.eq_dec i(S n));subst;auto;apply good;lia.
Qed.
Lemma bounded_form a (b:bounded a): forall v,exists yes,reflects v a yes.
Proof.
 induction b;intro v;unfold reflects in *.
 - exists(term_value v s =? term_value v t);split;[symmetry;apply Nat.eqb_eq|reflexivity].
 - exists(term_value v s <=? term_value v t);split;[symmetry;apply Nat.leb_le|reflexivity].
 - exists false;cbn [truth holds bit];intuition discriminate.
 - destruct(IHb1 v)as [p [hp tp]],(IHb2 v)as [q [hq tq]]. exists(negb p||q)%bool.
   cbn [truth holds];destruct p,q;cbn [bit negb orb] in *;intuition discriminate.
 - destruct(IHb1 v)as [p [hp tp]],(IHb2 v)as [q [hq tq]]. exists(p&&q)%bool.
   cbn [truth holds];destruct p,q;cbn [bit andb] in *;intuition discriminate.
 - destruct(IHb1 v)as [p [hp tp]],(IHb2 v)as [q [hq tq]]. exists(p||q)%bool.
   cbn [truth holds];unfold J;destruct p,q;cbn [bit orb] in *;intuition discriminate.
 - set(n:=term_value v t).
   destruct(list_bits n _ (fun i=>IHb(extend i v)))as [f table];exists(Observation.scan f n).
   cbn [BAll truth holds term_value extend];setoid_rewrite shift_term_value.
   rewrite Observation.scan_true,Cover.all_bits;split;split.
   + intros all i fit;apply (table i fit),all,fit.
   + intros all i fit;apply(table i fit),all,fit.
   + intros all i fit;apply(table i fit),all;apply bits;left;apply Nat.leb_le,fit.
   + intros all i bound;apply bits in bound as [ok|ans];[apply Nat.leb_le in ok|now apply explode].
     apply(table i ok),all,ok.
 - set(n:=term_value v t).
   destruct(list_bits n _ (fun i=>IHb(extend i v)))as [f table];exists(negb(Observation.scan(fun i=>negb(f i))n)).
   cbn [BEx truth holds term_value extend];
   rewrite Observation.scan_some,Cover.some_bits;split;split.
   + intros [i [fit row]];rewrite shift_term_value in fit;exists i;split;auto;apply(table i fit),row.
   + intros [i [fit row]];exists i;rewrite shift_term_value;split;auto;apply(table i fit),row.
   + intros h use;apply h;intros [i [bound row]];rewrite shift_term_value in bound;apply bits in bound as [fit|ans];auto.
     apply Nat.leb_le in fit;apply use;exists i;split;auto;apply(table i fit),row.
   + intros h use;apply h;intros [i [fit row]];apply use;exists i;rewrite shift_term_value;split;
     [apply bits;left;apply Nat.leb_le,fit|apply(table i fit),row].
Qed.
Lemma positive_intro a (plan:positive a) : forall v,holds v a -> truth R v a.
Proof.
 induction plan;intros v true_row.
 - destruct(bounded_form _ b v)as [[] [plain relative]];[apply relative;exact I|apply plain in true_row;discriminate].
 - destruct true_row;split;auto.
 - destruct true_row as [x row];intros use;apply use;exists x;auto.
Qed.
Lemma domain v i : truth R v(S.domain_at D.domain i).
Proof. apply renamed, (positive_intro _ domain_plan),standard. Qed.
Lemma ordinary a : forall v,truth R v(S.relativize D.domain a) <-> truth R v a.
Proof.
 induction a;intro v;cbn [S.relativize truth];try tauto.
 all:try solve[pose proof(IHa1 v);pose proof(IHa2 v);unfold J;tauto].
 - split;intros h x;[apply IHa,h,domain|intro guard;apply IHa,h].
 - unfold J;split;intros h use;apply h;
   [intros [x [_ row]];apply use;exists x;now apply IHa|
    intros [x row];apply use;exists x;split;[apply domain|now apply IHa]].
Qed.
Lemma predicate f : bounded(embed f).
Proof. induction f;cbn [embed];try solve[constructor;assumption|destruct p;constructor]. Qed.
Lemma measured f v : truth R v (scoped f) <-> bit R (Observation.eval f v).
Proof.
 unfold scoped;rewrite ordinary. destruct(bounded_form _ (predicate f) v)as [b [plain relative]].
 rewrite relative. assert(same:b=Observation.eval f v).
 { apply Bool.eq_true_iff_eq;rewrite <-plain;symmetry;apply Observation.exact_eval. }
 now rewrite same.
Qed.
End Bounded.
Print Assumptions bounded_form.
Print Assumptions measured.
