(** Bounded lookup checks for slicing a set by a relation on assignments.
    Registers 0..4 and the radix update are those of ModelTruth.Algebra. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates.
From ModelTruth Require Algebra.
From ModelPacking Require Reflection.
From TableHierarchy Require Import Sequent.
Import ListNotations FirstOrder FunctionalSyntax.

Definition mem x a := row (V 5) (V 6) (V x) (V a).
Definition selected r e a y := row (V 7) (V 8) (index (index (V r) (V e)) (V a)) (V y).
Local Definition r := 30.
Local Definition e := 31.
Local Definition a := 32.
Local Definition y := 33.
Local Definition x := 34.
Local Definition z := 35.
Definition parameters p := within r (V 2) (within e (V 1) (within a (V 0) p)).
Definition pushes := within e (V 1) (within x (V 0) (witness z (V 1) (Algebra.update e x z))).
Definition choices := parameters (witness y (V 0) (selected r e a y)).
Definition bit := Algebra.equivalent (mem x y) (Both (mem x a) (Algebra.incidence r z)).
Definition agree := parameters (within y (V 0) (Arr (selected r e a y)
  (within x (V 0) (within z (V 1) (Arr (Algebra.update e x z) bit))))).
Definition validator := Both pushes (Both choices agree).

Definition positive := witness z (V 1) (Both (Algebra.update e x z) (Algebra.incidence r z)).
Definition column := within x (V 0) (Algebra.equivalent (mem x y) (Both (mem x a) positive)).
Definition result := witness y (V 0) column.
Definition goal := parameters result.

Definition bounded : Reflection.bounded validator.
Proof.
  unfold validator,pushes,choices,agree,parameters,bit,selected,mem,Algebra.update,Algebra.equivalent,
    Algebra.incidence,row.
  repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
    apply Reflection.b_eq|discriminate].
Defined.

Local Lemma open_at H i p q (fresh : fresh i (q::H)) (d : seq H (Ex i p))
    (use : seq (p::H) q) : seq H q.
Proof.
  intros n v. eapply existential_elim; [exact (d n v)|].
  pose proof (up_ctx i (q::H) v fresh) as raised. injection raised as q_up ctx_up.
  pose proof (use _ (up v i)) as here. cbn [map] in here.
  rewrite q_up,ctx_up in here; exact here.
Qed.

Local Ltac member := first [left;reflexivity|right;member].
Local Ltac fact := apply hyp; member.
Local Ltac bounded_intro := apply allI;[reflexivity|apply impI].
Local Definition specialize_at H i j p (d : seq H (All i p)) (ok : safe i j p = true) :=
  allE H i j p ok d.
Local Ltac at_bound H i j f :=
  let bound := constr:(hyp H (Le (V i) (V j)) ltac:(member)) in
  let all := constr:(specialize_at H i i _ f eq_refl) in constr:(mp H _ _ all bound).
Local Ltac params H f :=
  let one := at_bound H r 2 f in let two := at_bound H e 1 one in at_bound H a 0 two.
Local Ltac push_exists H :=
  let cert := constr:(hyp H validator ltac:(member)) in
  let one := at_bound H e 1 constr:(leftp H _ _ cert) in at_bound H x 0 one.
Local Ltac read_bit H push :=
  let d := constr:(hyp H validator ltac:(member)) in
  let all := params H constr:(rightp H _ _ (rightp H _ _ d)) in
  let chosen := constr:(hyp H (Both (Le (V y) (V 0)) (selected r e a y)) ltac:(member)) in
  let out := constr:(mp H _ _ (specialize_at H y y _ all eq_refl) (leftp H _ _ chosen)) in
  let perx := constr:(mp H _ _ out (rightp H _ _ chosen)) in
  let perz := at_bound H x 0 perx in
  let allz := constr:(specialize_at H z z _ perz eq_refl) in
  constr:(mp H _ _ (mp H _ _ allz (leftp H _ _ push)) (rightp H _ _ push)).

(** The selected set is opened before the universally quantified membership
    query. Totality of the arithmetic update supplies an actual assignment. *)
Theorem derive : seq [validator] goal.
Proof.
  unfold goal,parameters; bounded_intro; bounded_intro; bounded_intro.
  match goal with |- seq ?H _ =>
    let cert := constr:(hyp H validator ltac:(member)) in
    let choice := params H constr:(leftp H _ _ (rightp H _ _ cert)) in
    apply (open_at H y (Both (Le (V y)(V 0)) (selected r e a y)) result eq_refl choice)
  end.
  unfold result. apply (exI _ y y (Both (Le (V y)(V 0)) column) eq_refl), pair.
  - eapply leftp; fact.
  - unfold column; bounded_intro. apply pair.
    + apply impI. match goal with |- seq ?H ?target =>
        let exists_z := push_exists H in
        apply (open_at H z (Both (Le (V z)(V 1)) (Algebra.update e x z)) target eq_refl exists_z)
      end.
      match goal with |- seq ?H _ =>
        let push := constr:(hyp H (Both (Le (V z) (V 1)) (Algebra.update e x z)) ltac:(member)) in
        let query := read_bit H push in
        let hit := constr:(hyp H (mem x y) ltac:(member)) in
        let bits := constr:(mp H _ _ (leftp H _ _ query) hit) in
        apply pair; [exact (leftp _ _ _ bits)|
          apply (exI _ z z (Both (Le (V z)(V 1)) (Both (Algebra.update e x z) (Algebra.incidence r z))) eq_refl),pair;[exact (leftp _ _ _ push)|
            apply pair;[exact (rightp _ _ _ push)|exact (rightp _ _ _ bits)]]]
      end.
    + apply impI. match goal with |- seq ?H ?target =>
        let premise := constr:(hyp H (Both (mem x a) positive) ltac:(member)) in
        apply (open_at H z (Both (Le (V z)(V 1)) (Both (Algebra.update e x z) (Algebra.incidence r z))) target eq_refl (rightp H _ _ premise))
      end.
      match goal with |- seq ?H _ =>
        let pushed := constr:(hyp H (Both (Le (V z) (V 1))
            (Both (Algebra.update e x z) (Algebra.incidence r z))) ltac:(member)) in
        let push := constr:(pair H _ _ (leftp H _ _ pushed) (leftp H _ _ (rightp H _ _ pushed))) in
        let premise := constr:(hyp H (Both (mem x a) positive) ltac:(member)) in
        let query := read_bit H push in
        apply (mp H _ _ (rightp H _ _ query)),pair;
          [exact (leftp H _ _ premise)|exact (rightp H _ _ (rightp H _ _ pushed))]
      end.
Qed.

Theorem run {n} G (v:nat->term n) (bank:derives G(fm v validator)) : derives G(fm v goal).
Proof. eapply implication_elim; [|exact bank]. eapply weakening; [exact (impI [] _ _ derive n v)|contradiction]. Qed.

Theorem at_parameters {n} G (v:nat->term n) (rel env setcode:term n)
    (bank:derives G(fm v validator)) (R:derives G(less_equal rel (v 2)))
    (E:derives G(less_equal env (v 1))) (A:derives G(less_equal setcode (v 0))) :
  derives G(fm (set (set (set v r rel) e env) a setcode) result).
Proof.
  pose proof (all_read G v r _ rel (run G v bank)) as d.
  pose proof (implication_elim _ _ _ _ d R) as all_e.
  pose proof (all_read G (set v r rel) e (Arr (Le (V e)(V 1)) (within a (V 0) result)) env all_e) as at_e.
  pose proof (implication_elim _ _ _ _ at_e E) as all_a.
  exact (implication_elim _ _ _ _ (all_read G (set (set v r rel) e env) a (Arr (Le (V a)(V 0)) result) setcode all_a) A).
Qed.

Print Assumptions derive.
Print Assumptions at_parameters.
