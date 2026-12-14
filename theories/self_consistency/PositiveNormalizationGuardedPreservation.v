(** Share one Can2 algebra before packaging its two endpoint values with
    low truth preservation. The package has exact fibre U4. Guard projection
    opens that same algebra; Map projection uses an inhabited constant U2
    family. No cumulative coercion or output guard assumption is introduced.
    The full projection and conjunction types have exact rank five. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables BranchingCarrier
  BranchingCarrierValidity.
Import ListNotations.

Module PositiveNormalizationGuardedPreservation.
Import CommonCodes Core Structural.

Definition B := NClosed GuardedTables.GuardedTables.boolean.
Definition Can b := GuardedTables.GuardedTables.Can 2 b.
Definition Holds b := BranchingCarrier.BranchingCarrier.Holds b.
Definition Map c e := nArrow (Holds c) (Holds e).
Definition And x y := BranchingCarrierValidity.BranchingCarrierValidity.And x y.
Definition endpoints := [(0,B);(1,B)].
Definition witnesses c e := [(12,Can c);(13,Can e);(14,Map c e)].
Definition can_algebra := [(40,nArrow B (NSort 2));
  (41,NApp (NVar 40) GuardedTables.GuardedTables.T);
  (42,NApp (NVar 40) GuardedTables.GuardedTables.F)].
Definition open_witnesses c e :=
  [(12,NApp (NVar 40) c);(13,NApp (NVar 40) e);(14,Map c e)].
Definition algebra c e := can_algebra ++ [(10,NSort 2);
  (11,npis (open_witnesses c e) (NVar 10))].
Definition guarded_preservation_type := close (npis endpoints (NSort 4)) eq_refl.
Definition guarded_preservation := close (nlams endpoints
  (npis (algebra (NVar 0) (NVar 1)) (NVar 10))) eq_refl.
Definition GP c e := napps (NClosed guarded_preservation) [c;e].

Theorem guarded_preservation_type_sorted :
  Typed ε guarded_preservation_type (𝓤 2).
Proof. RkCheck.certify_with 256. Qed.
Theorem guarded_preservation_typed :
  Typed ε guarded_preservation guarded_preservation_type.
Proof. RkCheck.certify_with 256. Qed.

Definition intro_type := close (npis
  (endpoints ++ witnesses (NVar 0) (NVar 1))
  (GP (NVar 0) (NVar 1))) eq_refl.
Definition intro := close (nlams
  (endpoints ++ witnesses (NVar 0) (NVar 1) ++
   algebra (NVar 0) (NVar 1))
  (napps (NVar 11)
    [napps (NVar 12) [NVar 40;NVar 41;NVar 42];
     napps (NVar 13) [NVar 40;NVar 41;NVar 42];NVar 14])) eq_refl.
Theorem intro_type_sorted : Typed ε intro_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem intro_typed : Typed ε intro intro_type.
Proof. RkCheck.certify_with 512. Qed.

Definition package_inputs := endpoints ++ [(2,GP (NVar 0) (NVar 1))].
Definition guard_type (target : bool) := close (npis package_inputs
  (Can (NVar (if target then 1 else 0))))
  (ltac:(destruct target;reflexivity)).
Definition guard (target : bool) := close
  (nlams (package_inputs ++ can_algebra)
    (napps (NVar 2) [NVar 40;NVar 41;NVar 42;
       NApp (NVar 40) (NVar (if target then 1 else 0));
       nlams (open_witnesses (NVar 0) (NVar 1))
         (NVar (if target then 13 else 12))]))
  (ltac:(destruct target;reflexivity)).
Theorem guard_type_sorted target : Typed ε (guard_type target) (𝓤 5).
Proof. destruct target;RkCheck.certify_with 512. Qed.
Theorem guard_typed target : Typed ε (guard target) (guard_type target).
Proof. destruct target;RkCheck.certify_with 512. Qed.
Definition source_guard_type := guard_type false.
Definition target_guard_type := guard_type true.
Definition source_guard := guard false.
Definition target_guard := guard true.
Theorem source_guard_typed : Typed ε source_guard source_guard_type.
Proof. exact (guard_typed false). Qed.
Theorem target_guard_typed : Typed ε target_guard target_guard_type.
Proof. exact (guard_typed true). Qed.

(** A genuinely rank-two inhabited constant family, without cumulativity. *)
Definition unit2 := close (NPi 0 (NSort 1)
  (nArrow (NVar 0) (NVar 0))) eq_refl.
Definition star2 := close (nlams [(0,NSort 1);(1,NVar 0)] (NVar 1)) eq_refl.
Theorem unit2_sorted : Typed ε unit2 (𝓤 2).
Proof. RkCheck.certify_with 64. Qed.
Theorem star2_typed : Typed ε star2 unit2.
Proof. RkCheck.certify_with 64. Qed.
Definition unit_witnesses c e :=
  [(12,NClosed unit2);(13,NClosed unit2);(14,Map c e)].
Definition preservation_type := close (npis package_inputs
  (Map (NVar 0) (NVar 1))) eq_refl.
Definition preservation := close (nlams package_inputs
  (napps (NVar 2)
    [NLam 40 B (NClosed unit2);NClosed star2;NClosed star2;
     Map (NVar 0) (NVar 1);
     nlams (unit_witnesses (NVar 0) (NVar 1)) (NVar 14)])) eq_refl.
Theorem preservation_type_sorted : Typed ε preservation_type (𝓤 5).
Proof. RkCheck.certify_with 512. Qed.
Theorem preservation_typed : Typed ε preservation preservation_type.
Proof. RkCheck.certify_with 512. Qed.

Definition guarded_input := [(0,B);(1,Can (NVar 0))].
Definition identity_type := close (npis guarded_input
  (GP (NVar 0) (NVar 0))) eq_refl.
Definition identity := close (nlams guarded_input
  (napps (NClosed intro) [NVar 0;NVar 0;NVar 1;NVar 1;
    NLam 20 (Holds (NVar 0)) (NVar 20)])) eq_refl.
Theorem identity_type_sorted : Typed ε identity_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem identity_typed : Typed ε identity identity_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition true_leaf_type := close (npis guarded_input
  (GP (NVar 0) GuardedTables.GuardedTables.T)) eq_refl.
Definition true_leaf := close (nlams guarded_input
  (napps (NClosed intro) [NVar 0;GuardedTables.GuardedTables.T;NVar 1;
    NClosed (GuardedTables.GuardedTables.canonical 2 true);
    NLam 20 (Holds (NVar 0)) (NClosed top_proof)])) eq_refl.
Theorem true_leaf_type_sorted : Typed ε true_leaf_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem true_leaf_typed : Typed ε true_leaf true_leaf_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition conjunction_inputs := [(0,B);(1,B);(2,B);
  (3,GP (NVar 0) (NVar 1));(4,GP (NVar 0) (NVar 2))].
Definition source_can := napps (NClosed source_guard) [NVar 0;NVar 1;NVar 3].
Definition left_can := napps (NClosed target_guard) [NVar 0;NVar 1;NVar 3].
Definition right_can := napps (NClosed target_guard) [NVar 0;NVar 2;NVar 4].
Definition conjunction_map := NLam 20 (Holds (NVar 0))
  (napps (NClosed BranchingCarrierValidity.BranchingCarrierValidity.intro)
    [NVar 1;left_can;NVar 2;right_can;
     napps (NClosed preservation) [NVar 0;NVar 1;NVar 3;NVar 20];
     napps (NClosed preservation) [NVar 0;NVar 2;NVar 4;NVar 20]]).
Definition conjunction_type := close (npis conjunction_inputs
  (GP (NVar 0) (And (NVar 1) (NVar 2)))) eq_refl.
Definition conjunction := close (nlams conjunction_inputs
  (napps (NClosed intro)
    [NVar 0;And (NVar 1) (NVar 2);source_can;
     napps (NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)
       [NVar 1;left_can;NVar 2;right_can];conjunction_map])) eq_refl.
Theorem conjunction_type_sorted : Typed ε conjunction_type (𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem conjunction_typed : Typed ε conjunction conjunction_type.
Proof. RkCheck.certify_with 2048. Qed.

End PositiveNormalizationGuardedPreservation.
Print Assumptions PositiveNormalizationGuardedPreservation.guarded_preservation_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.intro_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.source_guard_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.target_guard_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.preservation_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.identity_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.true_leaf_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.conjunction_typed.
Print Assumptions PositiveNormalizationGuardedPreservation.unit2_sorted.
Print Assumptions PositiveNormalizationGuardedPreservation.star2_typed.
