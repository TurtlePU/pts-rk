(** The actual finite-state type checker's decomposition of [A] => [B] => R.
    Generation is structural; neither A/B validity nor an output check result
    is supplied. The only validity premise is the complete head-type check. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTypeAutomatonNative.
Import ListNotations.
Module ResourceDuplicateTypeValidity.
Import CommonCodes Core Structural.
Import ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.

Definition Nil := NClosed (BC.atom GEmpty).
Definition One a := Construct false a Nil.
Definition Tail b r := Construct true (One b) r.
Definition Head a b r := Construct true (One a) (Tail b r).
Definition gen_nil := NClosed (BC.gen_atom GEmpty).
Definition GenOne a ga := napps (NClosed (constructor_generation false))
 [a;Nil;ga;gen_nil].
Definition GenTail b r gb gr := napps (NClosed (constructor_generation true))
 [One b;r;GenOne b gb;gr].
Definition GenHead a b r ga gb gr := napps (NClosed (constructor_generation true))
 [One a;Tail b r;GenOne a ga;GenTail b r gb gr].
Definition fields := [(0,BC.C);(1,BC.C);(2,BC.C);
 (3,BC.G (NVar 0));(4,BC.G (NVar 1));(5,BC.G (NVar 2))].
Definition gen_head_type := close (npis fields
 (BC.G (Head (NVar 0) (NVar 1) (NVar 2)))) eq_refl.
Definition gen_head := close (nlams fields
 (GenHead (NVar 0) (NVar 1) (NVar 2) (NVar 3) (NVar 4) (NVar 5))) eq_refl.
Theorem gen_head_type_sorted : Typed ε gen_head_type (𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem gen_head_typed : Typed ε gen_head gen_head_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition eliminate which left x y gx gy h :=
 napps (NClosed (valid_elim which left)) [x;y;gx;gy;h].
Definition head_elimination left h :=
 eliminate true left (One (NVar 0)) (Tail (NVar 1) (NVar 2))
  (GenOne (NVar 0) (NVar 3))
  (GenTail (NVar 1) (NVar 2) (NVar 4) (NVar 5)) h.
Definition tail_domain h := eliminate true true (One (NVar 1)) (NVar 2)
 (GenOne (NVar 1) (NVar 4)) (NVar 5) (head_elimination false h).
Definition domain_type (left:bool) := close (npis fields
 (nArrow (Valid true (Head (NVar 0) (NVar 1) (NVar 2)))
  (Valid true (NVar (if left then 0 else 1)))))
 (ltac:(destruct left;reflexivity)).
Definition domain (left:bool) := close (nlams (fields ++
 [(6,Valid true (Head (NVar 0) (NVar 1) (NVar 2)))])
 (eliminate false true (NVar (if left then 0 else 1)) Nil
  (NVar (if left then 3 else 4)) gen_nil
  (if left then head_elimination true (NVar 6) else tail_domain (NVar 6))))
 (ltac:(destruct left;reflexivity)).
Theorem domain_type_sorted left : Typed ε (domain_type left) (𝓤 7).
Proof. destruct left;RkCheck.certify_with 4096. Qed.
Theorem domain_typed left : Typed ε (domain left) (domain_type left).
Proof. destruct left;RkCheck.certify_with 8192. Qed.
End ResourceDuplicateTypeValidity.
Print Assumptions ResourceDuplicateTypeValidity.gen_head_typed.
Print Assumptions ResourceDuplicateTypeValidity.domain_typed.
