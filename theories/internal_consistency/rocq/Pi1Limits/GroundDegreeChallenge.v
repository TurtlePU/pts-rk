(** Agreement between the finite fields compiled outside the challenge
    binder and the same fields in the literal R4 program. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationLaws GroundDegreeObservationSize
 GroundDegreeSelector GroundDegreeMembership GroundDegreeLawArguments GroundDegreeCounter.
Import ListNotations Codes DirectRKernel.Core Structural.
Unset Implicit Arguments.

Fixpoint avoids t := match t with
| closed _ => True | name i => i<>15
| call a b | arrow a b | lambda _ a b => avoids a /\ avoids b
end.
Lemma natural t:avoids t->forall n m (rho:nat->Term nat n)(eta:nat->Term nat m)(f:Fin n->Fin m),
 (forall j,j<>15->rename f(rho j)=eta j)->rename f(scoped rho t)=scoped eta t.
Proof.
 induction t;cbn [scoped avoids];intros clean n' m rho eta f ok.
 - apply rename_lift_closed.
 - auto.
 - rewrite rename_application;f_equal;[apply IHt1|apply IHt2];tauto.
 - cbn [rename];f_equal;[apply IHt1;tauto|apply IHt2;[tauto|]].
   intros j hj;destruct(j=?i);[reflexivity|]. rewrite <-(ok j hj).
   unfold shift;rewrite !rename_comp;reflexivity.
 - rewrite rename_arrow;f_equal;[apply IHt1|apply IHt2];tauto.
Qed.
Lemma collect xs f:avoids f->(forall a,In a xs->avoids a)->avoids(spine xs f).
Proof. revert f;induction xs;intros;cbn [spine fold_left];auto.
 apply IHxs;[split;[assumption|apply H0;now left]|intros;apply H0;now right]. Qed.
Lemma poly q p xs:(forall a,In a xs->avoids a)->avoids(interpret q p xs).
Proof. intros safe;induction p;cbn [interpret spine fold_left avoids data];try tauto.
 destruct(lt_dec i(length xs));[apply safe,nth_In;assumption|rewrite nth_overflow;[exact I|lia]]. Qed.
Lemma result_type q H xs:(forall a,In a xs->avoids a)->avoids(body q H xs).
Proof.
 intros safe;assert(atom:forall a,avoids(formula q a xs)).
 { intros [x y|x y];cbn [formula ends negate spine fold_left avoids data bottom];intuition (apply poly;assumption). }
 unfold body,arrows;induction(hypotheses H);cbn [map fold_right avoids];auto.
Qed.
Lemma leaf q H xs:In H laws ->avoids(point_leaf q H xs).
Proof. intro law;destruct(law_shape _ law)as [_ [cap _]].
 unfold point_leaf;set(bs:=map _ _).
 assert(size:length bs<=3)by(unfold bs;rewrite length_map;assumption).
 destruct bs as [|a [|b [|c [|d rest]]]];try(cbn [length] in size;lia);
 destruct(truth q (GroundDegreeObservation.conclusion H) xs);repeat match goal with t:bool|-_=>destruct t end;
 vm_compute;intuition discriminate.
Qed.
Lemma tree q js pre P leaf':
 (forall i,In i js->i<4)->(forall xs,(forall a,In a xs->avoids a)->avoids(P xs))->
 (forall vs,avoids(leaf' vs))->avoids(split q js pre P leaf').
Proof.
 revert pre;induction js as [|i js ih];intros pre ids pred tip;[apply tip|].
 cbn [split avoids unit2];split;[|cbn [avoids];intuition discriminate].
 apply collect.
 - cbn [avoids padded];repeat split;try (specialize(ids i(or_introl eq_refl));lia).
   apply pred;intros a [p|[<-|r]]%in_app_iff;
    [apply in_map_iff in p as [j [<- _]];exact I|discriminate|
     apply in_map_iff in r as [j [<- mem]];cbn [avoids];specialize(ids j(or_intror mem));lia].
 - intros a [j [<- mem]]%in_map_iff;split;[exact I|apply ih;auto;intros;apply ids;now right].
Qed.
Lemma guards q ar t: ar<=4->avoids t->avoids(guard_lams q ar t).
Proof. intros cap base;unfold guard_lams.
 assert(small:forall i,In i(indices ar)->i<4)by(intros i mem;apply in_seq in mem;lia).
 revert small;generalize(indices ar);induction l;intros small;cbn [fold_right];auto.
 cbn [avoids];pose proof(small a(or_introl eq_refl));repeat split;try lia.
 apply IHl;intros;apply small;now right.
Qed.
Lemma points q t:avoids t->avoids(branches(indices q) q t).
Proof. intro base;unfold branches;generalize(indices q);induction l;cbn [fold_right avoids at_point];intuition discriminate. Qed.
Lemma admitted q ar op:ar<=4->avoids(admission q ar op).
Proof. intro cap;unfold admission;apply guards;auto;split;[split;exact I|].
 apply points,tree;[intros i mem;apply in_seq in mem;lia|intros;split;[discriminate|now apply poly]|intro;cbn [avoids];lia].
Qed.
Lemma fields q t:In t(observation q)->avoids t.
Proof. unfold observation;rewrite !in_app_iff;intros [member|[extra|horn]].
 - apply in_map_iff in member as [x [<- _]];exact I.
 - destruct extra as [<-|[<-|[<-|[<-|[]]]]];try (apply admitted;lia).
   unfold choose_point;split;[split;exact I|apply points;discriminate].
 - apply in_map_iff in horn as [H [<- law]];unfold horn_term;apply guards;[apply(law_shape _ law)|].
   apply tree;[intros i mem;apply in_seq in mem;pose proof(law_shape _ law);lia|apply result_type|intros;now apply leaf].
Qed.
Lemma outside q:map finish(observation q)=values q.
Proof. unfold observation,values,codes,admissions;rewrite !map_app,!map_map;f_equal.
 - rewrite <- (map_id (FiniteData.data_arguments q)) at 2;apply map_ext;intro;apply lift_closed_zero.
Qed.
Theorem same q A:challenge q(closed A)=counter q A.
Proof.
 unfold challenge,counter,finish;cbn [scoped];rewrite lift_closed_zero,scoped_spine.
 f_equal;f_equal;f_equal. rewrite <-outside,map_map.
 apply map_ext_in;intros t member;symmetry;unfold lift_closed at 1.
 apply natural;[apply(fields q t member)|]. intros j ne;apply Nat.eqb_neq in ne;rewrite ne.
 change (@lift_closed 1 Bottom=shift Bottom);rewrite lift_closed_shift,lift_closed_zero;reflexivity.
Qed.
Theorem order_contradiction n:Typed ε(no_back n)(Neg(LeAt(numeral(S n))(numeral n))).
Proof. unfold no_back;rewrite same;apply back_typed. Qed.
Print Assumptions same.
Print Assumptions order_contradiction.
