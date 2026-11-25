(** A rank-three Boolean observation carries a LOW payload in its true case.
    Its consumers derive canonicality and conditional low work; conjunction
    opens the output predicate before consuming either guarded input.
    The payload P:U0 cannot carry an actual C:U3 output or a state function;
    operational data and reusable stream evidence remain separate obligations.
    This is not six-rule closure, a native worker, or original-typing soundness. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables
  InternalComparisonFolds BranchingCarrier.
Import ListNotations.

Module ResourceConditionalObservations.
Import CommonCodes Core Structural.

Definition B := NClosed GuardedTables.GuardedTables.boolean.
Definition T := NClosed (GuardedTables.GuardedTables.point true).
Definition F := NClosed (GuardedTables.GuardedTables.point false).
Definition Holds := BranchingCarrier.BranchingCarrier.Holds.
Definition And b c := napps
  (NClosed InternalComparisonFolds.InternalComparisonFolds.conjunction) [b;c].

(** Good P b = Pi Q:Bool->U2. (P->Q true)->Q false->Q b.
    The fibre is EXACT U3; the complete family type is EXACT U2. *)
Definition good_fields := [(10,nArrow B (NSort 2));
  (11,nArrow (NVar 0) (NApp (NVar 10) T));
  (12,NApp (NVar 10) F)].
Definition good_type := close
  (npis [(0,NSort 0);(1,B)] (NSort 3)) eq_refl.
Definition good := close
  (nlams [(0,NSort 0);(1,B)]
    (npis good_fields (NApp (NVar 10) (NVar 1)))) eq_refl.
Definition Good p b := napps (NClosed good) [p;b].

Theorem good_type_sorted : Typed ε good_type (𝓤 2).
Proof. RkCheck.certify_with 512. Qed.
Theorem good_sorted : Typed ε good good_type.
Proof. RkCheck.certify_with 512. Qed.

Definition inputs := [(0,NSort 0);(1,B);(2,Good (NVar 0) (NVar 1))].
Definition guard_fields := [(10,nArrow B (NSort 2));
  (11,NApp (NVar 10) T);(12,NApp (NVar 10) F)].
Definition guard_type := close (npis inputs
  (GuardedTables.GuardedTables.Can 2 (NVar 1))) eq_refl.
Definition guard := close (nlams (inputs ++ guard_fields)
  (napps (NVar 2) [NVar 10;NLam 13 (NVar 0) (NVar 11);NVar 12])) eq_refl.

Theorem guard_type_sorted : Typed ε guard_type (𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem guard_typed : Typed ε guard guard_type.
Proof. RkCheck.certify_with 1024. Qed.

(** The false handler eliminates literal Holds(false)=beta Bottom only into
    P:U0. No higher falsity or high operational evidence is produced. *)
Definition conditional_type := close (npis inputs
  (nArrow (Holds (NVar 1)) (NVar 0))) eq_refl.
Definition conditional := close (nlams inputs
  (napps (NVar 2)
    [NLam 20 B (nArrow (Holds (NVar 20)) (NVar 0));
     nlams [(13,NVar 0);(14,Holds T)] (NVar 13);
     NLam 14 (Holds F) (NApp (NVar 14) (NVar 0))])) eq_refl.

Theorem conditional_type_sorted : Typed ε conditional_type (𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem conditional_typed : Typed ε conditional conditional_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition conjunction_inputs := [(0,NSort 0);(1,NSort 0);(2,NSort 0);
  (3,B);(4,B);(5,Good (NVar 0) (NVar 3));
  (6,Good (NVar 1) (NVar 4));
  (7,nArrow (NVar 0) (nArrow (NVar 1) (NVar 2)))].
Definition conjunction_fields := [(10,nArrow B (NSort 2));
  (11,nArrow (NVar 2) (NApp (NVar 10) T));
  (12,NApp (NVar 10) F)].
Definition conjunction_type := close (npis conjunction_inputs
  (Good (NVar 2) (And (NVar 3) (NVar 4)))) eq_refl.

(** Do not replace and(true,c) by c: that is only an explicit eta expansion.
    The inner motive keeps the literal conjunction and uses only its two
    canonical beta branches. The outer false branch reduces at opaque c. *)
Definition conjunction := close
  (nlams (conjunction_inputs ++ conjunction_fields)
    (napps (NVar 5)
      [NLam 20 B (NApp (NVar 10) (And (NVar 20) (NVar 4)));
       NLam 13 (NVar 0)
         (napps (NVar 6)
           [NLam 21 B (NApp (NVar 10) (And T (NVar 21)));
            NLam 14 (NVar 1)
              (NApp (NVar 11) (napps (NVar 7) [NVar 13;NVar 14]));
            NVar 12]);
       NVar 12])) eq_refl.

Theorem conjunction_type_sorted : Typed ε conjunction_type (𝓤 4).
Proof. RkCheck.certify_with 2048. Qed.
Theorem conjunction_typed : Typed ε conjunction conjunction_type.
Proof. RkCheck.certify_with 2048. Qed.

End ResourceConditionalObservations.

Print Assumptions ResourceConditionalObservations.good_type_sorted.
Print Assumptions ResourceConditionalObservations.good_sorted.
Print Assumptions ResourceConditionalObservations.guard_type_sorted.
Print Assumptions ResourceConditionalObservations.guard_typed.
Print Assumptions ResourceConditionalObservations.conditional_type_sorted.
Print Assumptions ResourceConditionalObservations.conditional_typed.
Print Assumptions ResourceConditionalObservations.conjunction_type_sorted.
Print Assumptions ResourceConditionalObservations.conjunction_typed.
