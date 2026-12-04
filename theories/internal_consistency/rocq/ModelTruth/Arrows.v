From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Uniform Require Import Language.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ModelQuery Require Physical.
From ModelTruth Require Algebra AlgebraSeed Slots.
From AppendixA Require FiniteCodes.

Theorem valid d s v (same:forall i,i<5 -> v i=AlgebraSeed.seed d s i) :
 Validation.holds v Physical.arrows.
Proof.
 pose proof (AlgebraSeed.counts d s) as [pos rpos].
 unfold Physical.arrows. rewrite Reflection.all_eval by discriminate. intros a A.
 apply (proj2(Reflection.all_eval _ 19 2 _ ltac:(discriminate)));intros b B.
 change (b<=v 2) in B. rewrite same in A,B by lia.
 change(a<=Nat.pred(AlgebraSeed.relations d s)) in A.
 change(b<=Nat.pred(AlgebraSeed.relations d s)) in B.
 set(t:=Slots.arrow (AlgebraSeed.count d s) a b).
 assert (ts:t<AlgebraSeed.relations d s) by apply AlgebraSeed.mask_fits.
 apply (proj2(Reflection.ex_eval _ 21 2 _ ltac:(discriminate))). exists t;split.
 - change(t<=v 2);rewrite same by lia;change(t<=Nat.pred(AlgebraSeed.relations d s));lia.
 - unfold Physical.arrow. apply (proj2(Reflection.all_eval _ 22 1 _ ltac:(discriminate))).
   intros e es. change(e<=v 1) in es;rewrite same in es by lia;change(e<=Nat.pred(AlgebraSeed.count d s))in es.
   set(env:=set(set(set(set v 20 a)19 b)21 t)22 e).
   change (Validation.holds env (Algebra.incidence 21 22) <->
      (Validation.holds env(Algebra.incidence 20 22)->Validation.holds env(Algebra.incidence 19 22))).
   assert (per:env 3=ModelData.Table.period(AlgebraSeed.bank d s)) by apply (same 3 ltac:(lia)).
   assert (bits:env 4=ModelData.Table.payload(AlgebraSeed.bank d s)Nat.testbit) by apply(same 4 ltac:(lia)).
   rewrite !(AlgebraSeed.incidence env d s _ 22 per bits) by
    (first [discriminate|change(e<AlgebraSeed.count d s);lia|exact ts|
            change(a<AlgebraSeed.relations d s);lia|change(b<AlgebraSeed.relations d s);lia]).
   change(FiniteCodes.member e t <-> (FiniteCodes.member e a->FiniteCodes.member e b)).
   unfold t,Slots.arrow;rewrite FiniteCodes.mask_spec;unfold FiniteCodes.member.
   destruct (Nat.testbit a e),(Nat.testbit b e);cbn;intuition (lia || discriminate).
Qed.
Definition bounded : Reflection.bounded Physical.arrows.
Proof.
 unfold Physical.arrows,Physical.arrow,Algebra.equivalent,Algebra.incidence,Certificates.row.
 repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_eq|discriminate].
Defined.
Theorem ground d s v (same:forall i,i<5 -> v i=AlgebraSeed.seed d s i) : GroundLogic.proves v Physical.arrows.
Proof. exact(proj1(Reflection.ground _ bounded v)(valid d s v same)). Qed.
Print Assumptions valid.
Print Assumptions ground.
