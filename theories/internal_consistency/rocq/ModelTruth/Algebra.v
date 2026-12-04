(** Relation witnesses are chosen once for every admitted assignment. The
    arithmetic update is a radix push with the oldest fixed-width digit dropped. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Certificates.
From ModelPacking Require Reflection.
From TableHierarchy Require Import Sequent.
Import ListNotations FirstOrder FunctionalSyntax.

Definition small r := Le (V r) (V 2).
Definition incidence r e := row (V 3) (V 4) (V r) (V e).
Definition equivalent a b := Both (Arr a b) (Arr b a).
Definition update e x z := witness 25 (V 0)
 (Eq (Plus (V x) (Times (Next (V 0)) (V e))) (Plus (V z) (Times (Next (V 1)) (V 25)))).
Definition box e p := within 23 (V 0) (within 24 (V 1) (Arr (update e 23 24) p)).
Definition negative r t := within 22 (V 1) (equivalent (incidence t 22) (Not (incidence r 22))).
Definition quantified r t := within 22 (V 1) (equivalent (incidence t 22) (box 22 (incidence r 24))).
Definition composed r t := within 22 (V 1) (equivalent (incidence t 22) (box 22 (Not (incidence r 24)))).
Definition closure (op : nat -> nat -> stmt) := within 20 (V 2) (witness 21 (V 2) (op 20 21)).
Definition laws := Both (closure negative) (closure quantified).
Definition goal := within 30 (V 2) (witness 32 (V 2) (composed 30 32)).

Definition bounded : Reflection.bounded laws.
Proof. unfold laws,closure,negative,quantified,incidence,box,update,equivalent,Not,row.
 repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_eq|apply Reflection.b_bot|discriminate].
Defined.

Local Ltac member := first [left;reflexivity|right;member].
Local Ltac fact := apply hyp; member.
Local Ltac bounded_intro := apply allI;[reflexivity|apply impI].
Local Definition specialize_at H i j p (d:seq H (All i p)) (ok:safe i j p=true) := allE H i j p ok d.
Local Ltac get_at H i j d bound :=
 let u:=fresh "specialized" in pose proof (specialize_at H i j _ d eq_refl) as u;
 exact (mp H _ _ u bound).

(** The elementary logical splice moves the complement equation through the
    selected universal relation, at a symbolic environment. *)
Local Lemma fold :
 seq [negative 30 31;quantified 31 32] (composed 30 32).
Proof.
 unfold composed; bounded_intro. apply pair.
 - apply impI. unfold box. bounded_intro. bounded_intro. apply impI.
   match goal with |- seq ?H _ =>
    assert (q : seq H (quantified 31 32)) by fact;
    assert (n : seq H (negative 30 31)) by fact;
    assert (env : seq H (Le (V 22)(V 1))) by fact;
    assert (child : seq H (Le (V 24)(V 1))) by fact;
    assert (i : seq H (Le (V 23)(V 0))) by fact;
    assert (edge : seq H (update 22 23 24)) by fact;
    assert (out : seq H (incidence 32 22)) by fact;
    assert (q0 : seq H (equivalent (incidence 32 22)(box 22 (incidence 31 24))))
      by (get_at H 22 22 q env);
    assert (n0 : seq H (equivalent (incidence 31 24)(Not(incidence 30 24))))
      by (get_at H 22 24 n child);
    pose proof (mp _ _ _ (leftp _ _ _ q0) out) as allx;
    assert (allz : seq H (within 24 (V 1) (Arr (update 22 23 24) (incidence 31 24))))
      by (get_at H 23 23 allx i);
    assert (use : seq H (Arr (update 22 23 24) (incidence 31 24)))
      by (get_at H 24 24 allz child);
    exact (mp _ _ _ (leftp _ _ _ n0) (mp _ _ _ use edge))
   end.
 - apply impI. match goal with |- seq ?H _ =>
   assert (q : seq H (quantified 31 32)) by fact;
   assert (env : seq H (Le (V 22)(V 1))) by fact;
   assert (q0 : seq H (equivalent (incidence 32 22)(box 22 (incidence 31 24))))
     by (get_at H 22 22 q env);
   apply (mp _ _ _ (rightp _ _ _ q0))
   end.
   unfold box;bounded_intro;bounded_intro;apply impI.
   match goal with |- seq ?H _ =>
    assert (allx : seq H (box 22 (Not(incidence 30 24)))) by fact;
    assert (n : seq H (negative 30 31)) by fact;
    assert (child : seq H (Le (V 24)(V 1))) by fact;
    assert (i : seq H (Le (V 23)(V 0))) by fact;
    assert (edge : seq H (update 22 23 24)) by fact;
    assert (n0 : seq H (equivalent (incidence 31 24)(Not(incidence 30 24))))
      by (get_at H 22 24 n child);
    assert (allz : seq H (within 24 (V 1) (Arr (update 22 23 24) (Not(incidence 30 24)))))
      by (get_at H 23 23 allx i);
    assert (use : seq H (Arr (update 22 23 24) (Not(incidence 30 24))))
      by (get_at H 24 24 allz child);
    exact (mp _ _ _ (rightp _ _ _ n0) (mp _ _ _ use edge))
   end.
Qed.

Local Lemma use_fold H (n : seq H (negative 30 31)) (q : seq H (quantified 31 32)) :
 seq H (composed 30 32).
Proof.
 pose proof (impI [] _ _ (impI _ _ _ fold)) as closed.
 intros ar e. pose proof (closed ar e) as f. cbn [map fm] in f.
 eapply implication_elim;[|exact(n ar e)].
 eapply implication_elim;[|exact(q ar e)].
 eapply weakening;[exact f|contradiction].
Qed.

Local Definition open_at H i j p q (d:seq H (Ex i p)) (F:fresh j (q::H)) (g:UniformTarget.Cut.free j p=false) (ok:safe i j p=true) := exE H i j p q F g ok d.

Theorem compose : seq [laws] goal.
Proof.
 unfold goal;bounded_intro.
 match goal with |- seq ?H ?target =>
   assert (r:seq H(small 30)) by fact;
   assert (both:seq H laws) by fact;
   assert (ex:seq H(witness 21 (V 2)(negative 30 21)))
     by (get_at H 20 30 (leftp _ _ _ both) r);
   apply (open_at H 21 31 _ target ex eq_refl eq_refl eq_refl)
 end.
 match goal with |- seq ?H ?target =>
   assert (prev:seq H (Both(small 31)(negative 30 31))) by fact;
   assert (both2:seq H laws) by fact;
   assert (ex2:seq H(witness 21 (V 2)(quantified 31 21)))
     by (get_at H 20 31 (rightp _ _ _ both2) (leftp _ _ _ prev));
   apply (open_at H 21 32 _ target ex2 eq_refl eq_refl eq_refl)
 end.
 match goal with |- seq ?H _ =>
   assert (negated:seq H (Both(small 31)(negative 30 31))) by fact;
   assert (boxed:seq H (Both(small 32)(quantified 31 32))) by fact;
   apply (exI _ 32 32 (Both(small 32)(composed 30 32)) eq_refl), pair;
   [exact (leftp _ _ _ boxed)|apply (use_fold _ (rightp _ _ _ negated) (rightp _ _ _ boxed))]
 end.
Qed.
Theorem run {n} G (v:nat->term n) (data:derives G(fm v laws)) : derives G(fm v goal).
Proof. eapply implication_elim;[|exact data]. eapply weakening;[exact(impI [] _ _ compose n v)|contradiction]. Qed.
Print Assumptions compose.
Print Assumptions run.
