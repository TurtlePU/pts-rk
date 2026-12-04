(** Standard witnesses for the fixed object-R laws, over the complete
    Boolean relation space on fixed-width assignments. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From AppendixA Require FiniteModel FiniteCodes.
From ModelTruth Require Algebra Table.
Module Data := ModelData.Table.

Definition count d s := (S d)^s.
Definition relations d s := 2^(count d s).
Definition bank d s := relations d s + count d s.
Definition seed d s i :=
 match i with
 | 0 => d | 1 => Nat.pred (count d s) | 2 => Nat.pred (relations d s)
 | 3 => Data.period (bank d s) | 4 => Data.payload (bank d s) Nat.testbit
 | _ => 0 end.
Definition pushed d s e x := (x+S d*e) mod count d s.

Lemma counts d s : 0 < count d s /\ 0 < relations d s.
Proof. unfold relations,count. split;apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia. Qed.
Lemma mask_fits pick m : FiniteCodes.mask pick m < 2^m.
Proof. apply FiniteCodes.low_bits. intros i hit. apply FiniteCodes.mask_spec in hit;tauto. Qed.

(** The bounded quotient in the object-language update is sufficient,
    including at width zero and on the singleton domain. *)
Lemma update_iff d s e x z (env:e<count d s) (obj:x<=d) (next:z<count d s) :
 (exists q, q<=d /\ x+S d*e = z+count d s*q) <-> z=pushed d s e x.
Proof.
 pose proof (counts d s) as [pos _]. unfold pushed. split.
 - intros [q [_ eqn]]. rewrite eqn,Nat.mul_comm with (n:=count d s),Nat.Div0.mod_add,Nat.mod_small;lia.
 - intros ->. exists ((x+S d*e)/count d s). split.
   + assert ((x+S d*e)/count d s < S d) by (apply Nat.Div0.div_lt_upper_bound;nia). lia.
   + pose proof (Nat.div_mod (x+S d*e)(count d s) ltac:(lia));lia.
Qed.
Definition frame d s r t e := set (set (set (seed d s) 20 r) 21 t) 22 e.
Definition extended (v:nat->nat) x z := set (set v 23 x) 24 z.

Lemma incidence v d s r e (per:v 3=Data.period(bank d s))
 (bits:v 4=Data.payload(bank d s) Nat.testbit) (rk:r<>10)(ek:e<>10)
 (small:v r<relations d s)(env:v e<count d s) :
 Validation.holds v (Algebra.incidence r e) <-> FiniteCodes.member (v e)(v r).
Proof.
 unfold Algebra.incidence. rewrite Validation.row_iff;try discriminate.
 - cbn [value]. rewrite per,bits. apply Data.read;
   pose proof (Table.ceiling (bank d s)); unfold bank in *; lia.
 - intros j;cbn [value];unfold set;now rewrite (proj2(Nat.eqb_neq _ _)rk).
 - intros j;cbn [value];unfold set;now rewrite (proj2(Nat.eqb_neq _ _)ek).
Qed.

Lemma box_iff d s r t e (rs:r<relations d s)(es:e<count d s) :
 Validation.holds (frame d s r t e) (Algebra.box 22 (Algebra.incidence 20 24)) <->
 forall x, x<=d -> FiniteCodes.member (pushed d s e x) r.
Proof.
 pose proof(counts d s) as [pos _]. unfold Algebra.box.
 rewrite Reflection.all_eval by discriminate. split.
 - intros all x obj. specialize (all x obj). apply Reflection.all_eval in all;[|discriminate].
   set (z:=pushed d s e x). assert (next:z<count d s) by (unfold z,pushed;apply Nat.mod_upper_bound;lia).
   specialize (all z ltac:(change(z<=Nat.pred(count d s));lia)).
   change (Validation.holds (extended (frame d s r t e) x z)(Algebra.update 22 23 24) ->
           Validation.holds (extended (frame d s r t e) x z)(Algebra.incidence 20 24)) in all.
   apply (proj1(incidence (extended (frame d s r t e) x z) d s 20 24 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) rs next)), all.
   change (exists q, q<=d /\ x+S d*e=z+S(Nat.pred(count d s))*q).
   rewrite Nat.succ_pred_pos by lia. now apply (proj2(update_iff d s e x z es obj next)).
 - intros all x obj. change (x<=d) in obj. apply (proj2 (Reflection.all_eval _ 24 1 _ ltac:(discriminate))).
   intros z next. change(z<=Nat.pred(count d s)) in next.
   change ((exists q, q<=d /\ x+S d*e=z+S(Nat.pred(count d s))*q) ->
           Validation.holds (extended (frame d s r t e) x z)(Algebra.incidence 20 24)).
   rewrite Nat.succ_pred_pos by lia. intro edge.
   apply (proj2(incidence (extended (frame d s r t e) x z) d s 20 24 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) rs ltac:(change(z<count d s);lia))).
   change (FiniteCodes.member z r). rewrite (proj1(update_iff d s e x z es obj ltac:(lia))edge). auto.
Qed.

Lemma output_bit d s r t e (ts:t<relations d s)(es:e<count d s) :
 Validation.holds (frame d s r t e)(Algebra.incidence 21 22) <-> FiniteCodes.member e t.
Proof. exact(incidence (frame d s r t e) d s 21 22 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) ts es). Qed.
Lemma input_bit d s r t e (rs:r<relations d s)(es:e<count d s) :
 Validation.holds (frame d s r t e)(Algebra.incidence 20 22) <-> FiniteCodes.member e r.
Proof. exact(incidence (frame d s r t e) d s 20 22 eq_refl eq_refl ltac:(discriminate) ltac:(discriminate) rs es). Qed.

Definition complement d s r := FiniteCodes.mask (fun e => negb (Nat.testbit r e)) (count d s).
Definition universal d s r := FiniteCodes.mask
 (fun e => forallb (fun x=> Nat.testbit r (pushed d s e x)) (seq 0 (S d))) (count d s).
Lemma universal_spec d s r e (es:e<count d s) :
 FiniteCodes.member e (universal d s r) <-> forall x,x<=d -> FiniteCodes.member (pushed d s e x) r.
Proof. unfold universal. rewrite FiniteCodes.mask_spec,forallb_forall.
 split;[intros [_ all] x h;apply all,in_seq;lia|intros all;split;auto;intros x h;apply in_seq in h;apply all;lia].
Qed.

Local Ltac close_relation d s make :=
 unfold Algebra.closure; rewrite Reflection.all_eval by discriminate; intros r rs;
 change(r<=Nat.pred(relations d s)) in rs;pose proof(counts d s) as [npos rpos];
 apply (proj2(Reflection.ex_eval _ 21 2 _ ltac:(discriminate)));
 set (t:=make d s r);assert(ts:t<relations d s) by apply mask_fits;
 exists t;split;[change(t<=Nat.pred(relations d s));lia|];
 apply (proj2(Reflection.all_eval _ 22 1 _ ltac:(discriminate)));
 intros e es;change(e<=Nat.pred(count d s)) in es.
Lemma negative d s : Validation.holds (seed d s)(Algebra.closure Algebra.negative).
Proof.
 close_relation d s complement.
 change (Validation.holds (frame d s r t e)(Algebra.incidence 21 22) <->
         ~Validation.holds (frame d s r t e)(Algebra.incidence 20 22)).
 rewrite output_bit,input_bit by lia.
 unfold t,complement. rewrite FiniteCodes.mask_spec. unfold FiniteCodes.member.
 destruct (Nat.testbit r e);cbn; intuition (discriminate || lia).
Qed.
Lemma quantified d s : Validation.holds (seed d s)(Algebra.closure Algebra.quantified).
Proof.
 close_relation d s universal.
 change (Validation.holds (frame d s r t e)(Algebra.incidence 21 22) <->
         Validation.holds (frame d s r t e)(Algebra.box 22(Algebra.incidence 20 24))).
 rewrite output_bit,box_iff by lia. apply universal_spec;lia.
Qed.
Theorem ground d s : proves (seed d s) Algebra.laws.
Proof. apply (proj1(Reflection.ground _ Algebra.bounded _)). split;[apply negative|apply quantified]. Qed.

(** The slice is taken inside an existing set of the actual Appendix A model.
    There is no assumption that the auxiliary relation code is itself a set in it. *)
Theorem slice k s r e (a:FiniteModel.element k) :
 exists b:FiniteModel.element k, forall x, FiniteModel.inc k x b <->
 FiniteModel.inc k x a /\ FiniteCodes.member (pushed (Data.top k) s e (FiniteModel.val k x)) r.
Proof.
 pose (pick:=fun x=> Nat.testbit r (pushed (Data.top k) s e (FiniteModel.val k x))).
 exists (exist _ (FiniteModel.select_bits k a pick)(FiniteModel.selection_bound k a pick)).
 intro x. change (FiniteCodes.member (FiniteModel.val k x)(FiniteModel.select_bits k a pick) <-> FiniteModel.inc k x a /\ pick x=true).
 rewrite FiniteModel.selection_spec. replace (FiniteModel.box k (FiniteModel.val k x)) with x;[reflexivity|].
 symmetry;apply FiniteModel.ext,FiniteModel.unbox,FiniteModel.bound.
Qed.
Print Assumptions update_iff.
Print Assumptions ground.
Print Assumptions slice.
