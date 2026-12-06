(** Primitive R inference nodes. Formula and context symbols carry no node charge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundEmitRules.
From Pi1Limits Require Import GroundProofRanks.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Fixpoint nodes {n G A} (p:@GroundEmitRules.derives n G A) : nat :=
  S (match p with
  | GroundEmitRules.implication_intro _ _ _ _ t | GroundEmitRules.conjunction_left _ _ _ _ t
  | GroundEmitRules.conjunction_right _ _ _ _ t | GroundEmitRules.disjunction_left _ _ _ _ t
  | GroundEmitRules.disjunction_right _ _ _ _ t | GroundEmitRules.universal_intro _ _ _ t
  | GroundEmitRules.universal_elim _ _ _ _ t | GroundEmitRules.existential_intro _ _ _ _ t
  | GroundEmitRules.classical _ _ _ t => nodes t
  | GroundEmitRules.implication_elim _ _ _ _ t u | GroundEmitRules.conjunction_intro _ _ _ _ t u
  | GroundEmitRules.equality_replace _ _ _ _ _ t u | GroundEmitRules.existential_elim _ _ _ _ t u =>
      nodes t + nodes u
  | GroundEmitRules.disjunction_elim _ _ _ _ _ t u v => nodes t + nodes u + nodes v
  | _ => 0 end).

Lemma weak {n G A} (p:@GroundEmitRules.derives n G A) : forall J move,
  nodes (GroundEmitRules.weakening G A p J move) = nodes p.
Proof. unfold GroundEmitRules.weakening. induction p;intros;cbn [GroundEmitRules.derives_rect GroundEmitRules.derives_rec nodes];
  rewrite ?IHp,?IHp1,?IHp2,?IHp3; reflexivity. Qed.
Lemma cast {n G} {A A':formula n} (e:A=A') (p:GroundEmitRules.derives G A) :
  nodes (eq_rect A (GroundEmitRules.derives G) p A' e) = nodes p.
Proof. destruct e;reflexivity. Qed.
Definition cost {n k G A} (p:@ticket n k G A) := nodes (proj1_sig p).
Lemma move_cost {n k G A} (p:@ticket n k G A) J h :
 cost (move p J h) = cost p.
Proof. destruct p;apply weak. Qed.
Lemma lift_cost {n k j G A} le (p:@ticket n k G A) :
 cost (@lift n G A k j le p) = cost p.
Proof. destruct p;reflexivity. Qed.
Lemma assume_cost {n G} A k h r : cost (@assume n G A k h r) = 1.
Proof. reflexivity. Qed.
Lemma scheme_cost {n G} A k ax r : cost (@scheme n G A k ax r) = 1.
Proof. reflexivity. Qed.
Lemma intro_cost {n G} A B k r p : cost (@imp_intro n G A B k r p) = S(cost p).
Proof. destruct p;reflexivity. Qed.
Lemma mp_cost {n G} A B k p q : cost (@mp n G A B k p q) = S(cost p+cost q).
Proof. destruct p,q;reflexivity. Qed.
Lemma inst_cost {n G} A t k p : cost (@inst n G A t k p) = S(cost p).
Proof. destruct p;reflexivity. Qed.
Lemma dne_cost {n G} A k p : cost (@dne n G A k p) = S(cost p).
Proof. destruct p;reflexivity. Qed.
Lemma replace_cost {n G} A s t k e p : cost (@change_equal n G A s t k e p) = S(cost e+cost p).
Proof. destruct p,e;reflexivity. Qed.

(* Reindexing a ticket along a term or formula equality preserves its tree. *)
Lemma rect_cost {X:Type} {n G k} (F:X->formula n) x y (e:x=y)
 (p:ticket k G(F x)) :
 cost (eq_rect x (fun z=>ticket k G(F z)) p y e) = cost p.
Proof. destruct e;reflexivity. Qed.
Lemma rect_r_cost {X:Type} {n G k} (F:X->formula n) x y (e:y=x)
 (p:ticket k G(F x)) :
 cost (eq_rect_r (fun z=>ticket k G(F z)) p e) = cost p.
Proof. destruct e;reflexivity. Qed.

Lemma rec_cost {X:Type} {n G k} (F:X->formula n) x y (e:x=y)
 (p:ticket k G(F x)) :
 cost (eq_rec x (fun z=>ticket k G(F z)) p y e) = cost p.
Proof. destruct e;reflexivity. Qed.
Lemma rec_r_cost {X:Type} {n G k} (F:X->formula n) x y (e:y=x)
 (p:ticket k G(F x)) :
 cost (eq_rec_r (fun z=>ticket k G(F z)) p e) = cost p.
Proof. destruct e;reflexivity. Qed.

Ltac cast_family X n P :=
 let family := constr:((ltac:(let z := fresh "index" in intro z;
   let A := eval cbv beta in (P z) in
   lazymatch A with @ticket _ _ _ ?F => exact F end)) : X -> formula n) in
 eval cbv beta in family.
Ltac cost_equality old h :=
 let T := type of h in
 lazymatch T with _ = ?rhs => replace old with rhs by (symmetry; exact h) end.
Ltac remove_cost_cast :=
 match goal with
 | |- context[@cost ?n ?k ?G ?A (?rec ?X ?x ?P ?p ?y ?e)] =>
   let H := lazymatch rec with
            | @eq_rec => constr:(@rec_cost)
            | @eq_rect => constr:(@rect_cost)
            | @eq_rec_r => constr:(@rec_r_cost)
            | @eq_rect_r => constr:(@rect_r_cost)
            end in
   let F := cast_family X n P in
   let h := constr:(H X n G k F x y e p) in
   let old := constr:(@cost n k G A (rec X x P p y e)) in cost_equality old h
 end.
(* Use the literal occurrence's formula index, which may be convertible to
   the displayed result of the constructor via a notation or substitution. *)
Ltac cost_instance fn lemma t :=
 lazymatch t with
 | fn => constr:(lemma)
 | ?prefix ?arg => let h := cost_instance fn lemma prefix in constr:(h arg)
 end.
Ltac price_rule fn lemma :=
 match goal with |- context[@cost ?n ?k ?G ?A ?p] =>
 let h := cost_instance fn lemma p in
 let old := constr:(@cost n k G A p) in cost_equality old h
 end.
Ltac count_rules := repeat first [rewrite mp_cost | rewrite intro_cost | rewrite inst_cost | rewrite dne_cost | rewrite assume_cost | rewrite scheme_cost | rewrite move_cost | rewrite lift_cost | rewrite replace_cost | remove_cost_cast].
Print Assumptions weak.
