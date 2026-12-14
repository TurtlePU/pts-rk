From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRStructural DirectRFiniteTables
 DirectRBinaryTables DirectRRelationTables DirectRPositive DirectRFiniteObservations DirectRFiniteCertificates.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
From Pi1Limits Require Import GroundDegreeSelector.
Import ListNotations Codes Structural FiniteTables BinaryTables RelationTables.
Unset Implicit Arguments.

Definition all_small {n} (xs:list(Term nat n)) b := forall t,In t xs -> nodes t<=b.
Lemma entries_cost {n} (xs:list(Term nat n)) b : all_small xs b -> cost xs<=length xs*S b.
Proof.
 unfold all_small,cost; induction xs;cbn [length fold_right Nat.mul];[lia|].
 intro fits. specialize(IHxs ltac:(intros;apply fits;now right)).
 pose proof(fits a (or_introl eq_refl));lia.
Qed.
Lemma spine_limit {n} (f:Term nat n) xs b : all_small xs b ->
 nodes(table_apply f xs)<=nodes f+length xs*S b.
Proof. intro ok;rewrite spine_cost;pose proof(entries_cost xs b ok);lia. Qed.
Lemma mapped {A n} (f:A->Term nat n) xs b :
 (forall i,In i xs->nodes(f i)<=b) -> all_small(map f xs)b.
Proof. intros h t [i [<- hi]]%in_map_iff; auto. Qed.
Lemma lift_size {n} t : nodes(@lift_closed n t)=nodes t.
Proof. apply nodes_rename. Qed.
Lemma shift_size {n}(t:Term nat n):nodes(shift t)=nodes t.
Proof. apply nodes_rename. Qed.
Lemma array_next {n}(xs:list(Term nat n)) b : 1<=b -> all_small xs b ->
 all_small(map shift xs++[V0])b.
Proof. intros one small t [left|[<-|[]]]%in_app_iff;[|exact one].
 apply in_map_iff in left as [x [<- hit]];rewrite shift_size;auto. Qed.
Lemma read_limit {n} (xs:list(Term nat n)) b i : nodes Bottom<=b ->
 all_small xs b -> nodes(nth i xs (lift_closed Bottom))<=b.
Proof.
 intros d h. destruct(Nat.lt_ge_cases i (length xs)).
 - apply h,nth_In;assumption.
 - rewrite nth_overflow by lia;now rewrite lift_size.
Qed.
Lemma carrier_limit q n : nodes(@selector_type q n)=1+2*q.
Proof. revert n;induction q;intro n;cbn [selector_type nodes];[lia|rewrite IHq;lia]. Qed.
Lemma projection_limit k n (args:list(Term nat n)) i b : nodes Bottom<=b ->
 all_small args b -> nodes(projection k i args)<=2*k+b.
Proof. revert n args;induction k;intros;cbn [projection nodes].
 - apply read_limit;auto.
 - pose proof(nodes_positive Bottom). specialize(IHk _ _ H (array_next args b ltac:(lia) H0));lia.
Qed.
Lemma point_limit q i : nodes(point q i)<=2*q+nodes Bottom.
Proof. apply projection_limit;[lia|intros t []]. Qed.
Lemma tabulate_limit k n (u:Term nat n) args perm b :
 nodes Bottom<=b -> all_small args b ->
 nodes(tabulate k u args perm)<=2*k+nodes u+length perm*S b.
Proof.
 revert n u args;induction k;intros;cbn [tabulate nodes].
 - pose proof(spine_limit u _ b (mapped _ perm b (fun i _=>read_limit args b i H H0)));rewrite length_map in H1;lia.
 - pose proof(nodes_positive Bottom). specialize(IHk _ (shift u) _ H (array_next args b ltac:(lia) H0)).
   rewrite shift_size in IHk;lia.
Qed.
Lemma binary_limit k n q op (u v:Term nat n) args b :
 nodes Bottom<=b -> all_small args b ->
 nodes(tabulate_binary k q op u v args)<=2*k+nodes u+q*S(nodes v+q*S b).
Proof.
 revert n u v args;induction k;intros;cbn [tabulate_binary nodes].
 - unfold rows.
   eapply Nat.le_trans;[apply (spine_limit _ _ (nodes v+q*S b))|rewrite length_map,length_seq;lia].
   apply mapped;intros i hi. eapply Nat.le_trans;[apply (spine_limit _ _ b)|rewrite length_map,length_seq;lia].
   apply mapped;intros;apply read_limit;assumption.
 - pose proof(nodes_positive Bottom). specialize(IHk _ (shift u)(shift v) _ H (array_next args b ltac:(lia) H0)).
   rewrite !shift_size in IHk;lia.
Qed.
Lemma relation_limit q r :
 nodes(relation_table q r)<=2*(2+2*q)+1+q*(2+q*S(nodes Bottom+nodes Top)).
Proof.
 unfold relation_table,relation_at,matrix;cbn [nodes];rewrite !carrier_limit.
 assert(h:forall i j,nodes(@entry 2 (r i j))<=nodes Bottom+nodes Top).
 { intros;unfold entry;destruct(r i j);rewrite lift_size;lia. }
 assert(l:all_small (map (fun i=>table_apply V0 (map (fun j=>@entry 2(r i j))(seq 0 q))) (seq 0 q))
             (1+q*S(nodes Bottom+nodes Top))).
 { apply mapped;intros. eapply Nat.le_trans;[apply(spine_limit _ _ (nodes Bottom+nodes Top))|rewrite length_map,length_seq;cbn [V0 nodes];lia].
   apply mapped;auto. }
 pose proof(spine_limit (@shift nat 1 V0) _ _ l) as bill.
 rewrite length_map,length_seq,shift_size in bill;cbn [V0 nodes] in bill;lia.
Qed.
Definition budget q := (10+nodes Bottom+nodes Top)*(q+2)*(q+2).
Lemma data_limits q : all_small(FiniteData.data_arguments q)(budget q).
Proof.
 intros t member;cbn [FiniteData.data_arguments In] in member.
 destruct member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];unfold budget.
 - rewrite carrier_limit;nia.
 - pose proof(point_limit q 0);nia.
 - unfold capped_successor,table;cbn [nodes];rewrite carrier_limit.
   pose proof(tabulate_limit q 1 V0 [] (capped_permutation q)(nodes Bottom) ltac:(lia) ltac:(intros t [])) as h.
   unfold capped_permutation in h;rewrite length_map,length_seq in h;fold(capped_permutation q) in h;cbn [nodes V0] in h;nia.
 - unfold capped_addition,binary_table;cbn [nodes];rewrite !carrier_limit.
   pose proof(binary_limit q 2 q (fun i j=>Nat.min (i+j)(pred q))(shift V0)V0 [] (nodes Bottom) ltac:(lia) ltac:(intros t [])) as h.
   rewrite shift_size in h;cbn [nodes V0] in h;nia.
 - unfold capped_multiplication,binary_table;cbn [nodes];rewrite !carrier_limit.
   pose proof(binary_limit q 2 q (fun i j=>Nat.min (i*j)(pred q))(shift V0)V0 [] (nodes Bottom) ltac:(lia) ltac:(intros t [])) as h.
   rewrite shift_size in h;cbn [nodes V0] in h;nia.
 - unfold FiniteCertificates.predicate,FiniteObservations.delta,Positive.Membership.
   cbn [nodes]. rewrite !carrier_limit. unfold Arrow at 1;cbn [nodes];rewrite shift_size,carrier_limit.
   assert(b:forall n (xs:list(Term nat n)) u, nodes(Positive.Arrows xs u)=nodes u+cost xs).
   { intros n xs;induction xs;intro u;cbn [Positive.Arrows fold_right];[unfold cost;cbn [fold_right];lia|].
     change (nodes(Arrow a(Positive.Arrows xs u))=nodes u+S(nodes a+cost xs)).
     unfold Arrow;cbn [nodes];rewrite shift_size,IHxs;lia. }
   rewrite b. unfold FiniteObservations.points.
   rewrite map_map. match goal with |- context[cost ?xs] =>
     pose proof(entries_cost xs (2+2*q+nodes Bottom)) as est end.
   specialize(est ltac:(apply mapped;intros i hi;cbn [nodes V0];
     rewrite shift_size,lift_size;pose proof(point_limit q i);lia)).
   rewrite length_map,length_seq in est;cbn [nodes V0] in *;rewrite shift_size;cbn [V0 nodes];nia.
 - pose proof(relation_limit q Nat.eqb);nia.
 - pose proof(relation_limit q Nat.leb);nia.
Qed.
Print Assumptions data_limits.
