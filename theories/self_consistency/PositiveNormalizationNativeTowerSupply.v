(** A native negative resource domain that retains an ambient tower.
    D(p) carries a number guard, a height h, the literal cap 2*h+1, an
    independent order p<=cap, and the original tower witness. Restriction
    changes only the number/order evidence; it never folds the tower graph.
    No source checking or normalization assertion occurs in D. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectREval.
From PTSrk.SelfConsistency Require Import ResourceSourceLiftBinary
 PositiveNormalizationNativeTower PositiveNormalizationNativeTowerOrder SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTowerSupply.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerOrder.PositiveNormalizationNativeTowerOrder.

Definition supply_fields p:=[(20,C);(21,C);(22,C);(23,Num p);
 (24,Cap(NVar 20)(NVar 21));(25,Le p(NVar 21));(26,Tower(NVar 20)(NVar 22))].
Definition continuation p:=npis(supply_fields p)bottom.
Definition domain:=close(NLam 0 C(nArrow(continuation(NVar 0))bottom))eq_refl.
Definition D p:=NApp(NClosed domain)p.
Definition domain_type:=close(nArrow C(NSort 12))eq_refl.
Definition introduction_type:=close(npis([(0,C)]++supply_fields(NVar 0))(D(NVar 0)))eq_refl.
Definition introduction:=close(nlams([(0,C)]++supply_fields(NVar 0)++
 [(27,continuation(NVar 0))])(napps(NVar 27)(map NVar[20;21;22;23;24;25;26])))eq_refl.
Theorem domain_sorted:Typed ε domain domain_type.
Proof. RkCheck.certify_with 8192. Qed.
Theorem introduction_type_sorted:Typed ε introduction_type(𝓤 12).
Proof. RkCheck.certify_with 8192. Qed.
Theorem introduction_typed:Typed ε introduction introduction_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  16384 introduction ε introduction_type 12);
 [constructor|exact introduction_type_sorted|vm_compute;reflexivity].
Qed.

Definition restrict_raw_args:=[(0,C);(1,C);(2,Num(NVar 0));
 (3,Le(NVar 0)(NVar 1));(4,D(NVar 1))].
Definition restrict_raw_type:=close(npis restrict_raw_args(D(NVar 0)))eq_refl.
Definition composed_order:=napps(NClosed trans)[NVar 0;NVar 1;NVar 21;NVar 3;NVar 25].
Definition restrict_raw:=close(nlams(restrict_raw_args++[(27,continuation(NVar 0))])
 (NApp(NVar 4)(nlams(supply_fields(NVar 1))
 (napps(NVar 27)[NVar 20;NVar 21;NVar 22;NVar 2;NVar 24;composed_order;NVar 26]))))eq_refl.
Theorem restrict_raw_type_sorted:Typed ε restrict_raw_type(𝓤 13).
Proof. RkCheck.certify_with 16384. Qed.
Theorem restrict_raw_typed:Typed ε restrict_raw restrict_raw_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 restrict_raw ε restrict_raw_type 13);
 [constructor|exact restrict_raw_type_sorted|vm_compute;reflexivity].
Qed.

Definition restrict_type:=close(npis[(0,C);(1,C);(2,NLe(NVar 0)(NVar 1));
 (3,D(NVar 1))](D(NVar 0)))eq_refl.
Definition restrict:=close(nlams[(0,C);(1,C);(2,NLe(NVar 0)(NVar 1));
 (3,D(NVar 1));(27,continuation(NVar 0))]
 (NApp(NVar 2)(nlams(numeric_fields(NVar 0)(NVar 1))
 (napps(NClosed restrict_raw)[NVar 0;NVar 1;NVar 30;NVar 32;NVar 3;NVar 27]))))eq_refl.
Theorem restrict_type_sorted:Typed ε restrict_type(𝓤 13).
Proof. RkCheck.certify_with 16384. Qed.
Theorem restrict_typed:Typed ε restrict restrict_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 restrict ε restrict_type 13);
 [constructor|exact restrict_type_sorted|vm_compute;reflexivity].
Qed.

(** A literal beta law: introduction followed by restriction passes the
    exact same height, cap, endpoint, cap certificate and tower certificate
    to the consumer. No observer lowering, reconstruction or eta rule. *)
Definition retention_args:=[(0,C);(1,C);(2,Num(NVar 0));(3,Le(NVar 0)(NVar 1))]++
 supply_fields(NVar 1).
Definition retention_left:=close(nlams retention_args
 (napps(NClosed restrict_raw)[NVar 0;NVar 1;NVar 2;NVar 3;
 napps(NClosed introduction)(NVar 1::map NVar[20;21;22;23;24;25;26])]))eq_refl.
Definition retention_right:=close(nlams retention_args
 (napps(NClosed introduction)[NVar 0;NVar 20;NVar 21;NVar 22;NVar 2;NVar 24;
 composed_order;NVar 26]))eq_refl.
Theorem restriction_retains_supply:retention_left =ᵝ retention_right.
Proof. apply(RkEval.convert_equal_sound 32768);vm_compute;reflexivity. Qed.
End PositiveNormalizationNativeTowerSupply.
Print Assumptions PositiveNormalizationNativeTowerSupply.domain_sorted.
Print Assumptions PositiveNormalizationNativeTowerSupply.introduction_typed.
Print Assumptions PositiveNormalizationNativeTowerSupply.restrict_raw_typed.
Print Assumptions PositiveNormalizationNativeTowerSupply.restrict_typed.
Print Assumptions PositiveNormalizationNativeTowerSupply.restriction_retains_supply.
