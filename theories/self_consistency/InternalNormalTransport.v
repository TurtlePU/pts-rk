(** Actual original-PTS laws for a candidate conversion invariant.
    C, NF and Down are explicit parameters, not asserted implementations of
    syntax, normality or reachability.  In particular no strip/confluence
    handler, source soundness or normalization theorem is assumed or proved.
    The exact instance uses C:U2, NF:C->U1 and Down:C->C->U4.  Its forward
    transport has rank5 and bidirectional transport rank7.  Opening the
    result Church algebra permits symmetry/composition without eliminating
    the pair at its own higher-ranked type. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
Import ListNotations.

Module InternalNormalTransport.
Import CommonCodes Core Structural.

Definition C := NVar 0.
Definition NF n := NApp (NVar 1) n.
Definition Down a n := napps (NVar 2) [a;n].
Definition parameters := [(0,NSort 2);(1,nArrow C (NSort 1));
  (2,nArrow C (nArrow C (NSort 4)))].
Definition Forward a b := npis [(10,C)]
  (nArrow (NF (NVar 10))
    (nArrow (Down a (NVar 10)) (Down b (NVar 10)))).
Definition Bi a b := npis [(20,NSort 5);
  (21,nArrow (Forward a b) (nArrow (Forward b a) (NVar 20)))] (NVar 20).

Definition forward_family := close
  (nlams (parameters++[(3,C);(4,C)]) (Forward (NVar 3) (NVar 4))) eq_refl.
Definition forward_family_type := close
  (npis (parameters++[(3,C);(4,C)]) (NSort 5)) eq_refl.
Definition bi_family := close
  (nlams (parameters++[(3,C);(4,C)]) (Bi (NVar 3) (NVar 4))) eq_refl.
Definition bi_family_type := close
  (npis (parameters++[(3,C);(4,C)]) (NSort 7)) eq_refl.

Theorem forward_family_type_sorted : Typed ε forward_family_type (𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem forward_family_typed : Typed ε forward_family forward_family_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem bi_family_type_sorted : Typed ε bi_family_type (𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem bi_family_typed : Typed ε bi_family bi_family_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition identity_forward a := nlams
  [(10,C);(11,NF (NVar 10));(12,Down a (NVar 10))] (NVar 12).
Definition compose_forward a f g := nlams
  [(10,C);(11,NF (NVar 10));(12,Down a (NVar 10))]
  (napps g [NVar 10;NVar 11;napps f [NVar 10;NVar 11;NVar 12]]).

Definition reflexivity_type := close
  (npis (parameters++[(3,C)]) (Bi (NVar 3) (NVar 3))) eq_refl.
Definition reflexivity_term := close
  (nlams (parameters++[(3,C);(20,NSort 5);
    (21,nArrow (Forward (NVar 3) (NVar 3))
      (nArrow (Forward (NVar 3) (NVar 3)) (NVar 20)))])
    (napps (NVar 21) [identity_forward (NVar 3);identity_forward (NVar 3)])) eq_refl.

Theorem reflexivity_type_sorted : Typed ε reflexivity_type (𝓤 7).
Proof. RkCheck.certify_with 2048. Qed.
Theorem reflexivity_typed : Typed ε reflexivity_term reflexivity_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition symmetry_type := close
  (npis (parameters++[(3,C);(4,C);(5,Bi (NVar 3) (NVar 4))])
    (Bi (NVar 4) (NVar 3))) eq_refl.
Definition symmetry_term := close
  (nlams (parameters++[(3,C);(4,C);(5,Bi (NVar 3) (NVar 4));
    (20,NSort 5);(21,nArrow (Forward (NVar 4) (NVar 3))
      (nArrow (Forward (NVar 3) (NVar 4)) (NVar 20)))])
    (napps (NVar 5) [NVar 20;
      nlams [(30,Forward (NVar 3) (NVar 4));(31,Forward (NVar 4) (NVar 3))]
        (napps (NVar 21) [NVar 31;NVar 30])])) eq_refl.

Theorem symmetry_type_sorted : Typed ε symmetry_type (𝓤 8).
Proof. RkCheck.certify_with 2048. Qed.
Theorem symmetry_typed : Typed ε symmetry_term symmetry_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition transitivity_type := close
  (npis (parameters++[(3,C);(4,C);(5,C);
    (6,Bi (NVar 3) (NVar 4));(7,Bi (NVar 4) (NVar 5))])
    (Bi (NVar 3) (NVar 5))) eq_refl.
Definition transitivity_term := close
  (nlams (parameters++[(3,C);(4,C);(5,C);
    (6,Bi (NVar 3) (NVar 4));(7,Bi (NVar 4) (NVar 5));
    (20,NSort 5);(21,nArrow (Forward (NVar 3) (NVar 5))
      (nArrow (Forward (NVar 5) (NVar 3)) (NVar 20)))])
    (napps (NVar 6) [NVar 20;
      nlams [(30,Forward (NVar 3) (NVar 4));(31,Forward (NVar 4) (NVar 3))]
        (napps (NVar 7) [NVar 20;
          nlams [(32,Forward (NVar 4) (NVar 5));(33,Forward (NVar 5) (NVar 4))]
            (napps (NVar 21)
              [compose_forward (NVar 3) (NVar 30) (NVar 32);
               compose_forward (NVar 5) (NVar 33) (NVar 31)])])])) eq_refl.

Theorem transitivity_type_sorted : Typed ε transitivity_type (𝓤 8).
Proof. RkCheck.certify_with 4096. Qed.
Theorem transitivity_typed : Typed ε transitivity_term transitivity_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition forward_projection_type := close
  (npis (parameters++[(3,C);(4,C);(5,Bi (NVar 3) (NVar 4))])
    (Forward (NVar 3) (NVar 4))) eq_refl.
Definition forward_projection := close
  (nlams (parameters++[(3,C);(4,C);(5,Bi (NVar 3) (NVar 4))])
    (napps (NVar 5) [Forward (NVar 3) (NVar 4);
      nlams [(30,Forward (NVar 3) (NVar 4));(31,Forward (NVar 4) (NVar 3))]
        (NVar 30)])) eq_refl.

Theorem forward_projection_type_sorted : Typed ε forward_projection_type (𝓤 8).
Proof. RkCheck.certify_with 2048. Qed.
Theorem forward_projection_typed : Typed ε forward_projection forward_projection_type.
Proof. RkCheck.certify_with 2048. Qed.

End InternalNormalTransport.
