(** Width-independent syntactic certificates for the literal eight table fields. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRStructural DirectRFiniteTables
 DirectRBinaryTables DirectRRelationTables DirectRPositive DirectRFiniteObservations DirectRFiniteCertificates.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
From Pi1Limits Require Import GroundDegreeShape.
Import ListNotations Codes Structural FiniteTables BinaryTables RelationTables.
Unset Implicit Arguments.
Definition small {n} (xs:list(Term nat n)) d := forall t,In t xs->stamp t<=d.
Lemma lift {n} t : stamp(@lift_closed n t)=stamp t.
Proof. apply stamp_rename. Qed.
Lemma up {n}(t:Term nat n):stamp(shift t)=stamp t.
Proof. apply stamp_rename. Qed.
Lemma arr {n} (a b:Term nat n):stamp(Arrow a b)=Nat.max(S(stamp a))(stamp b).
Proof. unfold Arrow;cbn [stamp];now rewrite up. Qed.
Lemma feed {n} xs (f:Term nat n) d:small xs d->stamp f<=d->stamp(table_apply f xs)<=d.
Proof. unfold table_apply;revert f;induction xs;intros f all hf;[exact hf|].
 cbn [fold_left];apply IHxs;[intros t member;apply all;now right|].
 cbn [stamp];apply Nat.max_lub;[exact hf|apply all;now left]. Qed.
Lemma entries {A n} xs (f:A->Term nat n) d:
 (forall i,In i xs->stamp(f i)<=d)->small(map f xs)d.
Proof. intros h t [i [<- hi]]%in_map_iff;auto. Qed.
Lemma variables {n}(xs:list(Term nat n)) d:small xs d->small(map shift xs++[V0])d.
Proof. intros ok t [a|[<-|[]]]%in_app_iff;[apply in_map_iff in a as [x [<- member]];rewrite up;auto|cbn [stamp V0];lia]. Qed.
Lemma lookup {n} (xs:list(Term nat n)) i d:stamp Bottom<=d->small xs d->stamp(nth i xs(lift_closed Bottom))<=d.
Proof. intros b all;destruct(Nat.lt_ge_cases i(length xs)).
 - apply all,nth_In;assumption.
 - rewrite nth_overflow by lia;now rewrite lift. Qed.
Lemma carrier q n:stamp(@selector_type q n)<=2.
Proof. revert n;induction q;intro n;cbn [selector_type stamp];[lia|specialize(IHq(S n));lia]. Qed.
Lemma project q n (xs:list(Term nat n)) i:small xs 2->stamp(projection q i xs)<=2.
Proof. revert n xs;induction q;intros n xs all;cbn [projection stamp].
 - apply lookup;[vm_compute;lia|exact all].
 - apply Nat.max_lub;[lia|apply IHq,variables,all]. Qed.
Lemma point_rank q i:stamp(point q i)<=2.
Proof. apply project;intros t []. Qed.
Lemma table_rank k n (u:Term nat n) xs perm:small xs 2->stamp u<=2->stamp(tabulate k u xs perm)<=2.
Proof. revert n u xs;induction k;intros;cbn [tabulate stamp].
 - apply feed;[apply entries;intros;apply lookup;[vm_compute;lia|assumption]|assumption].
 - apply Nat.max_lub;[lia|apply IHk;[apply variables|rewrite up];assumption]. Qed.
Lemma binary_rank k n q op (u v:Term nat n) xs:small xs 2->stamp u<=2->stamp v<=2->
 stamp(tabulate_binary k q op u v xs)<=2.
Proof. revert n u v xs;induction k;intros;cbn [tabulate_binary stamp].
 - apply feed;[unfold rows;apply entries;intros;apply feed;[apply entries;intros;apply lookup;[vm_compute;lia|assumption]|assumption]|assumption].
 - apply Nat.max_lub;[lia|apply IHk;[apply variables|rewrite up|rewrite up];assumption]. Qed.
Lemma relation q r:stamp(relation_table q r)<=3.
Proof. unfold relation_table,relation_at,matrix;cbn [stamp].
 repeat apply Nat.max_lub;try (pose proof(carrier q 0);pose proof(carrier q 1);lia).
 apply feed;[apply entries;intros;apply feed;[apply entries;intros;unfold entry;destruct(r i i0);rewrite lift;vm_compute;lia|cbn [V0 stamp];lia]|rewrite up;cbn [V0 stamp];lia].
Qed.
Lemma arrows {n} xs (t:Term nat n) d:small xs d->stamp t<=S d->stamp(Positive.Arrows xs t)<=S d.
Proof. induction xs;intros s st;[exact st|]. change (stamp(Arrow a(Positive.Arrows xs t))<=S d).
 rewrite arr;apply Nat.max_lub;[pose proof(s a (or_introl eq_refl));lia|apply IHxs;[intros u m;apply s;now right|assumption]]. Qed.
Lemma membership q:stamp(FiniteCertificates.predicate q)<=5.
Proof.
 unfold FiniteCertificates.predicate,FiniteObservations.delta,Positive.Membership.
 cbn [stamp]. rewrite arr. cbn [stamp]. repeat apply Nat.max_lub;try (pose proof(carrier q 0);pose proof(carrier q 1);lia).
 eapply Nat.le_trans;[apply (arrows _ _ 3)|lia].
 - unfold FiniteObservations.points;rewrite map_map;apply entries;intros i hi;cbn [stamp V0].
   rewrite up,lift;pose proof(point_rank q i);lia.
 - cbn [stamp V0];rewrite up;cbn [stamp V0];lia.
Qed.
Theorem data q:small(FiniteData.data_arguments q)5.
Proof. intros t member;cbn [FiniteData.data_arguments In] in member.
 destruct member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
 - pose proof(carrier q 0);lia.
 - pose proof(point_rank q 0);lia.
 - unfold capped_successor,table;cbn [stamp];pose proof(carrier q 0).
   pose proof(table_rank q 1 V0 [] (capped_permutation q) ltac:(intros t []) ltac:(cbn [V0 stamp];lia));lia.
 - unfold capped_addition,binary_table;cbn [stamp];pose proof(carrier q 0);pose proof(carrier q 1).
   pose proof(binary_rank q 2 q (fun i j=>Nat.min (i+j)(pred q))(shift V0)V0 []
    ltac:(intros t []) ltac:(rewrite up;cbn [V0 stamp];lia) ltac:(cbn [V0 stamp];lia));lia.
 - unfold capped_multiplication,binary_table;cbn [stamp];pose proof(carrier q 0);pose proof(carrier q 1).
   pose proof(binary_rank q 2 q (fun i j=>Nat.min (i*j)(pred q))(shift V0)V0 []
    ltac:(intros t []) ltac:(rewrite up;cbn [V0 stamp];lia) ltac:(cbn [V0 stamp];lia));lia.
 - apply membership.
 - pose proof(relation q Nat.eqb);lia.
 - pose proof(relation q Nat.leb);lia.
Qed.
Print Assumptions data.
