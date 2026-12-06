(** Arithmetic rows for a rank interval and a bit. Coordinates are the
    ordinary Ackermann code and the code of the complete set at its rank. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Certificates Selector.
From UniformTest Require Order.
From UniformEmpty Require Carrier.
Import FirstOrder FunctionalSyntax.

(** Register 0 is the exponent, 1 its value. No unrelated power row can
    serve as the result: the final row is inside the functional table. *)
Definition power_table :=
 Both (Le (N 1) (V 1)) (Both (Le (V 0) (V 1))
 (Ex 2 (Ex 3 (Both (functional 6 7 8 power (V 1))
 (Both (power (N 0) (N 1)) (Both (power (V 0) (V 1))
 (increment power (fun a b => Eq b (Plus a a)) (V 0) (V 1)))))))).
(** x is the bit index, y is the set code. y = (2q+1) * 2^x + remainder. *)
Definition bit_template := witness 1 (V 16)
 (Both power_table (witness 14 (V 16) (witness 15 (V 16)
 (Both (Le (Next (V 15)) (V 1))
       (Eq (V 16) (Plus (Times (Next (Plus (V 14) (V 14))) (V 1)) (V 15))))))).
Definition bit {n} (x y : term n) :=
 fm (fun i => if Nat.eqb i 16 then y else x) bit_template.

(** The two level tests have formal height and capacity as their only
    free arguments. Use scoped R binders for their existential inputs. *)
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Local Notation "'shift' x" := (trename fsucc x) (at level 10).
Definition band {n} (x t : term n) :=
 conjunction (less_equal t (successor t))
 (disjunction (conjunction (equal x zero) (equal t zero))
 (existential (existential
 (conjunction (level v1 v0)
 (conjunction (level (successor v1) (successor (shift (shift t))))
 (conjunction (less_equal v0 (shift (shift x)))
              (less_equal (shift (shift x)) (shift (shift t))))))))).

Definition self_band {n} (c : Carrier.carrier n) (x h : term n) :=
 conjunction (Carrier.domain c h) (conjunction (band x h) (band h h)).
Definition only_band {n} (c : Carrier.carrier n) (x h : term n) :=
 universal (implication (self_band (Carrier.lift c) (shift x) v0) (equal v0 (shift h))).
Definition selected_band {n} (c : Carrier.carrier n) (x h : term n) :=
 conjunction (self_band c x h) (conjunction (only_band c x h) (only_band c h h)).
Definition any_band {n} (c : Carrier.carrier n) (x : term n) :=
 existential (selected_band (Carrier.lift c) (shift x) v0).
(** If the search finds no unambiguous admissible interval, the code is
    represented by its diagonal. The standard readback excludes this fallback. *)
Definition row {n} (c : Carrier.carrier n) (x h : term n) :=
 conjunction (Carrier.domain c x)
 (disjunction (selected_band c x h) (conjunction (equal x h) (neg (any_band c x)))).
Definition admitted {n} (c : Carrier.carrier n) (x h : term n) :=
 conjunction (row c x h) (row c h h).
Definition member {n} (x h y k : term n) :=
 conjunction (Order.member h k) (disjunction (equal y k) (bit x y)).

Lemma full_admitted {n} G c (x h : term n) :
 derives G (admitted c x h) -> derives G (admitted c h h).
Proof. intro a; apply conjunction_intro; exact (conjunction_right _ _ _ _ a). Qed.
Lemma full_edge {n} G (x h y k : term n) :
 derives G (member x h y k) -> derives G (member h h k k).
Proof. intro edge; apply conjunction_intro.
 - exact (conjunction_left _ _ _ _ edge).
 - apply disjunction_left, equality_refl.
Qed.
Lemma no_loop {n} G (x h : term n) : derives G (neg (member x h x h)).
Proof. apply implication_intro. eapply implication_elim; [|apply equality_refl].
 eapply conjunction_right, conjunction_left. apply hypothesis; now left. Qed.

Print Assumptions full_admitted.
Print Assumptions full_edge.
