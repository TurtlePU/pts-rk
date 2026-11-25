(** Uniform native consumers of joint checking/lifting histories. Open the
    existing three checking algebras before the U4 fold: neither a rank-16
    endpoint trace nor a function from one is placed in its motive. Both
    checking endpoints and the original source-lift endpoints are derived.
    The beta square remains independent raw operation data in the history. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationLiftTrace LowValidityRankPilot SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationLiftEndpoints.
Import CommonCodes Core Structural
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace
  PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.

Definition pick (target:bool) a b := NVar(if target then b else a).
Definition endpoint_indices target k := match k with
 |KN|KA=>[pick target 1 2;NVar 3;NVar 4]
 |KW=>[pick target 1 2;NVar 3;pick target 4 5;NVar 6] end.
Definition motive target k := nlams(indices k)
 (napps(NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.predicate_name k))
   (endpoint_indices target k)).
Definition case_arguments target r := match r with
 |n_atomic=>[pick target 11 12;NVar 13;NVar 14;NVar 40]
 |n_lambda|a_product=>[pick target 12 13;pick target 14 15;NVar 16;NVar 17;
    NVar 18;NVar 19;NVar 40;NVar 41]
 |n_expand=>[pick target 11 12;NVar 13;pick target 14 15;NVar 16;
    NVar 17;NVar 18;NVar 40;NVar 41]
 |a_sort=>[NVar 11]
 |a_variable|a_sort_variable_mismatch=>[pick target 11 12]
 |a_application=>[pick target 11 12;pick target 13 14;NVar 15;NVar 16;
    NVar 17;NVar 18;NVar 40;NVar 41]
 |w_beta=>[pick target 12 13;pick target 14 15;pick target 16 17;pick target 18 19;
    NVar 20;NVar 21;NVar 22;NVar 23;pick target 32 33;NVar 40;NVar 41]
 |w_function=>[pick target 11 12;pick target 13 14;NVar 15;pick target 16 17;
    NVar 18;NVar 40]
 end.
Definition endpoint_case target r := nlams(args_from(motive target KN)(motive target KA)(motive target KW)r)
 (napps(NVar(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.method r))
   (case_arguments target r)).
Definition inputs k := indices k++[(7,napps(NClosed(trace k))(map(fun it=>NVar(fst it))(indices k)))].
Definition endpoint_type target k := close(npis(inputs k)
 (napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace k))
   (endpoint_indices target k)))(ltac:(destruct target,k;reflexivity)).
Definition endpoint target k := close(nlams(inputs k++
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.fields)
 (napps(NVar 7)([motive target KN;motive target KA;motive target KW]++
   map(endpoint_case target)rules)))(ltac:(destruct target,k;reflexivity)).
Theorem endpoint_type_sorted target k : Typed ε(endpoint_type target k)(𝓤 17).
Proof. destruct target,k;RkCheck.certify_with 16384. Qed.
Theorem endpoint_typed target k : Typed ε(endpoint target k)(endpoint_type target k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(endpoint target k)ε(endpoint_type target k)17);
  [constructor|exact(endpoint_type_sorted target k)|].
 destruct target,k;vm_compute;reflexivity.
Qed.

(** A second opened-algebra fold derives the actual original Lift relation.
    For W, value=true selects its computed head target; source term lifting
    is selected by value=false. N/A need only the latter. *)
Definition lift_unit := nArrow(NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)
 (NClosed LowValidityRankPilot.LowValidityRankPilot.unit3).
Definition lift_star := NLam 99(NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)(NVar 99).
Definition lift_indices value k := match k with
 |KW=>[NVar 0;pick value 1 4;pick value 2 5]
 |KN|KA=>[NVar 0;NVar 1;NVar 2] end.
Definition lift_body value k := match value,k with
 |true,KN|true,KA=>lift_unit
 |_,_=>napps(NVar 800)(lift_indices value k) end.
Definition lift_motive value k := nlams(indices k)(lift_body value k).
Definition old_use h := ResourceSourceLift.ResourceSourceLift.use_lift h.
Definition lift_case_body (value:bool) r :=
 if value then match r with
 |w_beta=>old_use(NVar 34)
 |w_function=>napps(NVar 805)[NVar 10;NVar 16;NVar 17;NVar 13;NVar 14;
    NVar 40;old_use(NVar 30)]
 |_=>lift_star end
 else match r with
 |n_atomic|n_expand=>NVar 40
 |n_lambda|a_product=>napps(NVar(if match r with n_lambda=>true|_=>false end then 804 else 803))
    [NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;NVar 30;NVar 40;NVar 41]
 |a_sort=>napps(NVar 801)[NVar 10;NVar 11;NVar 30]
 |a_variable|a_sort_variable_mismatch=>napps(NVar 802)[NVar 10;NVar 11;NVar 12;NVar 30]
 |a_application=>napps(NVar 805)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 40;NVar 41]
 |w_beta=>napps(NVar 805)[NVar 10;Binary TLam(NVar 12)(NVar 14);
    Binary TLam(NVar 13)(NVar 15);NVar 16;NVar 17;
    napps(NVar 804)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;
      NVar 30;NVar 40;old_use(NVar 31)];NVar 41]
 |w_function=>napps(NVar 805)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;
    NVar 40;old_use(NVar 30)] end.
Definition lift_case value r := nlams(args_from(lift_motive value KN)(lift_motive value KA)(lift_motive value KW)r)
 (lift_case_body value r).
Definition lifted_type k := close(npis(inputs k)
 (napps(NClosed ResourceSourceLift.ResourceSourceLift.lifting)(lift_indices false k)))
 (ltac:(destruct k;reflexivity)).
Definition lifted k := close(nlams(inputs k++ResourceSourceLift.ResourceSourceLift.fields)
 (napps(NVar 7)([lift_motive false KN;lift_motive false KA;lift_motive false KW]++
   map(lift_case false)rules)))(ltac:(destruct k;reflexivity)).
Definition lifted_value_type := close(npis(inputs KW)
 (napps(NClosed ResourceSourceLift.ResourceSourceLift.lifting)(lift_indices true KW)))eq_refl.
Definition lifted_value := close(nlams(inputs KW++ResourceSourceLift.ResourceSourceLift.fields)
 (napps(NVar 7)([lift_motive true KN;lift_motive true KA;lift_motive true KW]++
   map(lift_case true)rules)))eq_refl.
Theorem lifted_type_sorted k : Typed ε(lifted_type k)(𝓤 17).
Proof. destruct k;RkCheck.certify_with 16384. Qed.
Theorem lifted_typed k : Typed ε(lifted k)(lifted_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768(lifted k)ε(lifted_type k)17);
  [constructor|exact(lifted_type_sorted k)|].
 destruct k;vm_compute;reflexivity.
Qed.
Theorem lifted_value_type_sorted : Typed ε lifted_value_type(𝓤 17).
Proof. RkCheck.certify_with 16384. Qed.
Theorem lifted_value_typed : Typed ε lifted_value lifted_value_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 lifted_value ε lifted_value_type 17);
  [constructor|exact lifted_value_type_sorted|vm_compute;reflexivity].
Qed.
End PositiveNormalizationLiftEndpoints.
Print Assumptions PositiveNormalizationLiftEndpoints.endpoint_typed.
Print Assumptions PositiveNormalizationLiftEndpoints.lifted_typed.
Print Assumptions PositiveNormalizationLiftEndpoints.lifted_value_typed.
