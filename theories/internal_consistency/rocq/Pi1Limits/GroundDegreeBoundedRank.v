(** Static bound on all original annotations in the emitted R4 scheme. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs.
From Pi1Limits Require Import GroundDegree GroundDegreeShape GroundDegreeTableRank
 GroundDegreeObservation GroundDegreeObserverRank GroundDegreeBoundedRealizer
 GroundDegreeArithmetic GroundDegreeStock GroundDegreeMarks.
Import ListNotations Codes.
Unset Implicit Arguments.

Lemma arithmetic t:applications stock t -> stamp t<=14.
Proof.
 induction 1;[|cbn [stamp];lia].
 assert(ok:forallb(fun x=>stamp x<=?14)stock=true) by (vm_compute;reflexivity).
 apply (proj1(forallb_forall _ _)ok) in H;now apply Nat.leb_le.
Qed.
Lemma atoms {k} n (x:Term nat k):stamp x<=14->stamp(CaseAt n x)<=16.
Proof.
 assert(all:forall (xs:list(Term nat k)),small xs 14->stamp(FlatOr xs)<=16).
 { intro xs;induction xs;intro h;unfold FlatOr in *;cbn [fold_right].
   - rewrite lift;vm_compute;lia.
   - rewrite arr;unfold Neg;rewrite arr,lift. change (stamp Bottom) with 1.
     specialize(IHxs ltac:(intros t member;apply h;now right));pose proof(h a (or_introl eq_refl));apply Nat.max_lub;[lia|exact IHxs]. }
 intro sx;apply all;intros t [member|[<-|[]]]%in_app_iff.
 - apply in_map_iff in member as [i [<- _]];unfold EqAt;cbn [stamp];rewrite !lift.
   pose proof(numeral_grade i);assert(stamp Equality<=14) by (vm_compute;lia);lia.
 - unfold LeAt;cbn [stamp];rewrite !lift;pose proof(numeral_grade(S n));assert(stamp Order<=14) by (vm_compute;lia);lia.
Qed.
Lemma motive n:stamp(lam Domain (InvariantAt n V0))<=20.
Proof. unfold InvariantAt;cbn [stamp];rewrite !arr,!up;cbn [stamp V0];unfold GAt;cbn [stamp V0];rewrite lift.
 pose proof(atoms n (@V0 0) ltac:(cbn [V0 stamp];lia)).
 assert(stamp Domain<=14 /\ stamp G<=14) by (vm_compute;lia);lia.
Qed.
Definition list_cap xs d := forall t,In t xs->grade t<=d.
Lemma nth_cap xs i d:list_cap xs d->grade bottom<=d->grade(nth i xs bottom)<=d.
Proof. intros h b;destruct(Nat.lt_ge_cases i(length xs));[apply h,nth_In;assumption|rewrite nth_overflow by lia;exact b]. Qed.
Lemma flat_cap xs:list_cap xs 14->grade(flat xs)<=16.
Proof. induction xs;intro h;cbn [flat fold_right grade negate];[vm_compute;lia|].
 specialize(IHxs ltac:(intros t ht;apply h;now right));pose proof(h a (or_introl eq_refl)).
 change (grade bottom) with 1 in *;apply Nat.max_lub;[lia|exact IHxs]. Qed.

(** The arithmetic fields all use fixed monomorphic heads. Each supplied
    proof or object occurs only in argument position in these helpers. *)
Ltac split_caps := repeat (apply Nat.max_lub).
Ltac cap_leaf :=
 lazymatch goal with
 | |-Nat.max _ _<=_=>apply Nat.max_lub;cap_leaf
 | |-stamp(numeral _)<=14=>apply numeral_grade
 | |-stamp(Kernel.observed_numeral _)<=14=>apply arithmetic,observations
 | |-stamp(Kernel.ground_order_proof _ _)<=14=>apply arithmetic,order_tree
 | |-stamp(Kernel.ground_mul_proof _ _)<=14=>apply arithmetic,multiplication_tree
 | |-stamp(Kernel.ground_add_proof _ _)<=14=>apply arithmetic,addition_tree
 | |-stamp ?t<=_=> is_ground t;vm_compute;lia
 | _ => first [assumption|lia]
 end.
Ltac term_cap := cbv beta iota zeta delta [grade invoke spine fold_left List.app
   num obs fields observed term_of numerical threshold obj equality order seen refl
   ord_refl sym trans ord_trans transport_order ground_order unary binary congr];cap_leaf.
Lemma alternatives n x:grade x<=14->list_cap(choices n x)14.
Proof. intro ok;intros t [t1|[<-|[]]]%in_app_iff;
 [apply in_map_iff in t1 as [i [<- _]]|];term_cap. Qed.
Lemma finite_atoms n x:grade x<=14->list_cap(small_atoms n x)14.
Proof. intros ok t [i [<- _]]%in_map_iff;term_cap. Qed.
Lemma handlers xs start b d:16<=d->list_cap xs 14->grade b<=d->grade(bind_choices start xs b)<=d.
Proof. unfold bind_choices;intros;apply branches;[|assumption].
 intros i _;cbn [negate grade];change (grade bottom) with 1.
 pose proof(nth_cap xs i 14 H0 ltac:(vm_compute;lia));lia. Qed.
Lemma case_tree n x proof k h d:15<=d->grade x<=14->grade proof<=d->
 (forall i,grade(k i (name h))<=d)->grade(cases n x proof k h)<=d.
Proof. intros;unfold cases;apply forest;[assumption|intros t [i [<- _]]%in_map_iff].
 cbn [grade];pose proof(nth_cap _ i 14 (alternatives n x H0) ltac:(vm_compute;lia));specialize(H2 i);lia. Qed.

Definition object_cap x := grade(term_of x)<=14 /\ grade(observed x)<=14.
Lemma numerical_cap n:object_cap(numerical n).
Proof. split;term_cap. Qed.
Lemma unary_cap x:object_cap x->object_cap(unary x).
Proof. intros [a b];split;term_cap. Qed.
Lemma binary_cap mul x y:object_cap x->object_cap y->object_cap(binary mul x y).
Proof. intros [a b][c d];destruct mul;split;term_cap. Qed.
Lemma output_cap n x j eqj:object_cap x->grade eqj<=14->grade(output n x j eqj)<=14.
Proof. intros [a b] h;unfold output;destruct(j<=?n);term_cap. Qed.
Lemma positive_cap n x i e:object_cap x->grade e<=14->grade(positive n x i e)<=14.
Proof. intros [a b] h;unfold positive;destruct(i<=?n);term_cap. Qed.
Lemma finite_cap n mul x y i j ei ej:object_cap x->object_cap y->grade ei<=14->grade ej<=14->
 grade(finite_pair n mul x y i j ei ej)<=14.
Proof. intros X Y ei' ej';unfold finite_pair;apply output_cap;[apply binary_cap;assumption|].
 destruct X,Y,mul;term_cap. Qed.
Lemma zero_cap n right x y h:object_cap x->object_cap y->grade h<=14->grade(mixed_zero n right x y h)<=14.
Proof. intros X Y hh;unfold mixed_zero;apply output_cap;[apply binary_cap;assumption|].
 destruct X,Y,right;term_cap. Qed.
Lemma branch_cap n mul x y i j ei ej:object_cap x->object_cap y->grade ei<=14->grade ej<=14->
 grade(binary_branch n mul x y i j ei ej)<=14.
Proof.
 intros X Y E F;unfold binary_branch;destruct((i<=?n)&&(j<=?n));[now apply finite_cap|].
 destruct(mul&&(i=?0));[now apply zero_cap|]. destruct(mul&&(j=?0));[now apply zero_cap|].
 pose proof(positive_cap n x i ei X E);pose proof(positive_cap n y j ej Y F).
 destruct(negb(i<=?n)),mul;destruct X,Y;term_cap.
Qed.
Ltac finite_list := first [apply alternatives;term_cap|apply finite_atoms;term_cap].
Ltac relax14 := eapply Nat.le_trans with (m:=14);[term_cap|lia].
Ltac expr_bound :=
 lazymatch goal with
 | |-grade(bind_choices _ _ _)<=_=>apply handlers;[lia|finite_list|expr_bound]
 | |-grade(cases _ _ _ _ _)<=_=>apply case_tree;[lia|term_cap|expr_bound|intro;cbn beta;expr_bound]
 | |-grade(flat _)<=_=>eapply Nat.le_trans;[apply flat_cap;finite_list|lia]
 | |-grade(lambda _ _ _)<=_=>cbn [grade];expr_bound
 | |-grade(arrow _ _)<=_=>cbn [grade];expr_bound
 | |-grade(call _ _)<=_=>cbn [grade];expr_bound
 | |-Nat.max _ _<=_=>apply Nat.max_lub;expr_bound
 | |-S _<=S _=>apply le_n_S;expr_bound
 | |-grade(invariant _ _)<=_=>unfold invariant;cbn [grade];expr_bound
 | |-stamp(lam Domain (InvariantAt _ V0))<=_=>eapply Nat.le_trans;[apply motive|lia]
 | |-grade(spine _ _)<=_=>cbn [spine fold_left];expr_bound
 | |-grade(output _ _ _ _)<=_=>eapply Nat.le_trans;[apply output_cap;[split;term_cap|term_cap]|lia]
 | |-grade(binary_branch _ _ _ _ _ _ _ _)<=_=>eapply Nat.le_trans;[apply branch_cap;[split;term_cap|split;term_cap|term_cap|term_cap]|lia]
 | |-grade(if ?b then _ else _)<=_=>destruct b;expr_bound
 | |-stamp(no_back _)<=_=>eapply Nat.le_trans;[apply upper_order|lia]
 | |-grade(closed(no_back _))<=_=>eapply Nat.le_trans;[apply upper_order|lia]
 | |-grade(name _)<=_=>cbn [grade];lia
 | |-grade(closed(𝓤 _))<=_=>cbn [grade stamp];lia
 | |-stamp(𝓤 _)<=_=>cbn [stamp];lia
 | _=>first [assumption | relax14 | term_cap | lia | match goal with |-?g=>idtac "unsolved" g end]
 end.
Lemma base_cap n:grade(initial n)<=22.
Proof. unfold initial,pack_inv;cbn beta iota zeta;expr_bound. Qed.
Lemma step_cap n:grade(step n)<=22.
Proof. unfold step,receive_inv;cbn beta iota zeta;expr_bound. Qed.
Lemma combine_cap n mul:grade(combine n mul)<=22.
Proof. destruct mul;unfold combine,receive_inv;cbn beta iota zeta;expr_bound. Qed.
Theorem full n:stamp(bounded_term n)<=22.
Proof.
 unfold bounded_term;eapply Nat.le_trans;[apply finished|].
 unfold receive_inv;cbn beta iota zeta.
 assert(all:grade(spine [closed(lam Domain(InvariantAt n V0));initial n;step n;combine n false;combine n true](name 1))<=22).
 { apply forest;[cbn [grade];lia|intros t [<-|[<-|[<-|[<-|[<-|[]]]]]];[cbn [grade];pose proof(motive n);lia|apply base_cap|apply step_cap|apply combine_cap|apply combine_cap]]. }
 remember (spine [closed(lam Domain(InvariantAt n V0));initial n;step n;combine n false;combine n true](name 1)) as fold in *.
 expr_bound.
Qed.
Print Assumptions full.
