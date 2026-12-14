From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRKernel DirectRFiniteLawElimination DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
From Pi1Limits Require Import GroundDegree GroundDegreeShape GroundDegreeTableRank
 GroundDegreeObservation GroundDegreeObservationSize GroundDegreeMarks.
Import ListNotations Codes FiniteLawElimination.
Unset Implicit Arguments.

Fixpoint grade t := match t with closed a=>stamp a|name _=>2
 | call a b=>Nat.max(grade a)(grade b)
 | lambda _ a b|arrow a b=>Nat.max(S(grade a))(grade b) end.
Lemma compile t:forall n (env:nat->Term nat n),
 (forall i,stamp(env i)<=2)->stamp(scoped env t)<=grade t.
Proof. induction t;intros;cbn [scoped stamp grade].
 - now rewrite lift.
 - apply H.
 - apply Nat.max_le_compat;auto.
 - apply Nat.max_le_compat;[apply le_n_S;auto|apply IHt2].
   intro j;cbn beta;destruct(j=?i);[cbn [V0 stamp];lia|rewrite up;auto].
 - rewrite arr;apply Nat.max_le_compat;[apply le_n_S|];auto.
Qed.
Lemma finished t:stamp(finish t)<=grade t.
Proof. apply compile;intro i;vm_compute;lia. Qed.
Lemma data_grade q i:grade(GroundDegreeObservation.data q i)<=5.
Proof. unfold GroundDegreeObservation.data;cbn [grade];destruct(Nat.lt_ge_cases i(length(FiniteData.data_arguments q))).
 - apply (GroundDegreeTableRank.data q),nth_In;assumption.
 - rewrite nth_overflow by lia;vm_compute;lia. Qed.
Lemma polynomial q op vs:(forall v,In v vs->grade v<=5)->grade(interpret q op vs)<=5.
Proof. intros h;induction op;cbn [interpret spine fold_left grade].
 - destruct(Nat.lt_ge_cases i(length vs));[apply h,nth_In;assumption|rewrite nth_overflow by lia;vm_compute;lia].
 - apply data_grade.
 - pose proof(data_grade q 2);lia.
 - pose proof(data_grade q 3);lia.
 - pose proof(data_grade q 4);lia.
Qed.
Lemma atom_grade q a vs:(forall v,In v vs->grade v<=5)->grade(formula q a vs)<=6.
Proof. intro ok;destruct a as [x y|x y];cbn [formula ends negate spine fold_left grade bottom];
 pose proof(polynomial q x vs ok);pose proof(polynomial q y vs ok);pose proof(data_grade q 6);pose proof(data_grade q 7);
 change (stamp Bottom) with 1;lia. Qed.
Lemma body_grade q H vs:(forall v,In v vs->grade v<=5)->grade(body q H vs)<=7.
Proof. intro h;unfold body,arrows;pose proof(atom_grade q (conclusion H) vs h).
 induction(hypotheses H);cbn [map fold_right grade];[lia|pose proof(atom_grade q a vs h);lia]. Qed.
Lemma forest xs f d : grade f<=d->(forall a,In a xs->grade a<=d)->grade(spine xs f)<=d.
Proof. revert f;induction xs;intros;[assumption|].
 cbn [spine fold_left];apply IHxs;[cbn [grade];pose proof(H0 a (or_introl eq_refl));lia|intros;apply H0;now right]. Qed.
Lemma branches (xs:list nat) f A id d:(forall i,In i xs->grade(A i)<d)->grade f<=d->
 grade(fold_right(fun i t=>lambda(id i)(A i)t) f xs)<=d.
Proof. induction xs;intros;cbn [fold_right grade];[assumption|].
 apply Nat.max_lub;[apply H;now left|apply IHxs;[intros;apply H;now right|assumption]]. Qed.
Lemma leaves c H vs:In H laws ->grade(point_leaf c H vs)<=7.
Proof.
 intros law;destruct(law_shape _ law) as [_ [len _]]. unfold point_leaf;set(bs:=map _ _) in *.
 assert(bl:length bs<=3) by (unfold bs;rewrite length_map;assumption).
 destruct bs as [|b [|d [|e [|g extra]]]];try(cbn [length] in bl;lia);
 destruct(truth c (conclusion H) vs);repeat match goal with t:bool|-_=>destruct t end;vm_compute;lia.
Qed.
Lemma split_grade q todo pre Q leaf:
 (forall xs,(forall v,In v xs->grade v<=5)->grade(Q xs)<=7)->
 (forall ids,grade(leaf ids)<=7)->grade(split q todo pre Q leaf)<=7.
Proof. intros target endcase;revert pre;induction todo as [|i rest ih];intro pre;[apply endcase|].
 cbn [split grade];apply Nat.max_lub;[|vm_compute;lia].
 apply forest.
 - cbn [grade padded];repeat apply Nat.max_lub;try lia.
   + unfold GroundDegreeObservation.carrier;cbn [grade];pose proof(GroundDegreeTableRank.carrier q 0);lia.
   + vm_compute;lia.
   + apply target;intros v [a|[<-|a]]%in_app_iff;
     [apply in_map_iff in a as [j [<- _]];unfold at_point;cbn [grade];pose proof(point_rank q j);lia|
      cbn [grade];lia|apply in_map_iff in a as [j [<- _]];cbn [grade];lia].
 - intros v [j [<- _]]%in_map_iff;cbn [grade];apply Nat.max_lub;[vm_compute;lia|apply ih].
Qed.
Lemma guard_grade q n t:grade t<=7->grade(guard_lams q n t)<=7.
Proof. unfold guard_lams;generalize(indices n);intro xs;induction xs;cbn [fold_right grade];intro gt;auto.
 specialize(IHxs gt);pose proof(data_grade q 5);pose proof(GroundDegreeTableRank.carrier q 0);unfold GroundDegreeObservation.carrier;cbn [grade]. apply Nat.max_lub;[lia|apply Nat.max_lub;[lia|exact IHxs]].
Qed.
Lemma choose_grade q t:grade t<=7 ->
 grade(fold_right (fun i b=>lambda (16+i)(call(name 14)(at_point q i)) b)t(indices q))<=7.
Proof. intros;apply branches;[intros i _;cbn [grade at_point];pose proof(point_rank q i);lia|assumption]. Qed.
Lemma admission_grade q n op:grade(admission q n op)<=7.
Proof. unfold admission;apply guard_grade;cbn [grade];apply Nat.max_lub.
 - cbn [GroundDegreeObservation.carrier grade stamp];pose proof(GroundDegreeTableRank.carrier q 0);lia.
 - apply choose_grade,split_grade;[intros xs h;cbn [grade];pose proof(polynomial q op xs h);lia|intro;cbn [grade];lia].
Qed.
Lemma fields q t:In t(observation q)->grade t<=7.
Proof. unfold observation;rewrite !in_app_iff;intros [member|[extra|horn]].
 - apply in_map_iff in member as [x [<- h]];cbn [grade];pose proof(GroundDegreeTableRank.data q x h);lia.
 - destruct extra as [<-|[<-|[<-|[<-|[]]]]];try apply admission_grade.
   unfold choose_point;cbn [grade];apply Nat.max_lub;[cbn [GroundDegreeObservation.carrier grade stamp];pose proof(GroundDegreeTableRank.carrier q 0);lia|apply choose_grade;cbn [grade];lia].
 - apply in_map_iff in horn as [H [<- ok]];unfold horn_term;apply guard_grade,split_grade;[apply body_grade|intro;now apply leaves].
Qed.
Lemma challenge_rank q A:stamp(challenge q(closed A))<=Nat.max(S(stamp A))7.
Proof. eapply Nat.le_trans;[apply finished|];cbn [grade];apply Nat.max_le_compat_l.
 apply Nat.max_lub;[apply forest;[cbn [grade];lia|apply fields]|vm_compute;lia]. Qed.
Lemma numeral_grade n:stamp(numeral n)<=14.
Proof. induction n;[vm_compute;lia|cbn [numeral stamp];apply Nat.max_lub;[vm_compute;lia|assumption]]. Qed.
Lemma upper_eq m n:stamp(neq m n)<=15.
Proof. unfold neq;eapply Nat.le_trans;[apply challenge_rank|].
 unfold EqAt;cbn [stamp];rewrite lift;pose proof(numeral_grade m);pose proof(numeral_grade n).
 assert(stamp Equality<=14) by (vm_compute;lia);lia. Qed.
Lemma upper_order n:stamp(no_back n)<=15.
Proof. unfold no_back;eapply Nat.le_trans;[apply challenge_rank|].
 unfold LeAt;cbn [stamp];rewrite lift;pose proof(numeral_grade(S n));pose proof(numeral_grade n).
 assert(stamp Order<=14) by (vm_compute;lia);lia. Qed.
Print Assumptions upper_eq.
Print Assumptions upper_order.
