(** Generation can be retained without forming an existential state.
    For a fixed answer R:U6, (forall x:C, Gen x -> P x -> R) has rank U7.
    Its endomorphisms have rank U8 and fit the EXISTING tower motive.
    One-step generation/validity laws are explicit parameters of this
    reusable iteration theorem, not assumptions added to the domain. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectREval.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceSourceLiftBinary
 PositiveNormalizationNativeTower PositiveNormalizationNativeTowerSupply
 PositiveNormalizationNativeTowerIteration SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeContinuation.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerSupply.PositiveNormalizationNativeTowerSupply
 PositiveNormalizationNativeTowerIteration.PositiveNormalizationNativeTowerIteration.

Definition G:=BranchingCarrier.BranchingCarrier.G.
Definition invariant:=nArrow C(NSort 4).
Definition input_fields P:=[(911,C);(916,G(NVar 911));(912,NApp P(NVar 911))].
Definition continuation_family:=close(nlams[(900,NSort 6);(904,invariant)]
 (npis(input_fields(NVar 904))(NVar 900)))eq_refl.
Definition K R P:=napps(NClosed continuation_family)[R;P].
Definition continuation_type:=close(npis[(900,NSort 6);(904,invariant)](NSort 7))eq_refl.
Definition transition_type:=close(npis[(911,C);(916,G(NVar 911))]C)eq_refl.
Definition next g:=napps g[NVar 911;NVar 916].
Definition generation_law:=close(NLam 905(NClosed transition_type)
 (npis[(911,C);(916,G(NVar 911))](G(next(NVar 905)))))eq_refl.
Definition validity_law:=close(nlams[(904,invariant);(905,NClosed transition_type)]
 (npis(input_fields(NVar 904))(NApp(NVar 904)(next(NVar 905)))))eq_refl.
Definition parameters:=[(900,NSort 6);(904,invariant);(905,NClosed transition_type);
 (906,NApp(NClosed generation_law)(NVar 905));
 (908,napps(NClosed validity_law)[NVar 904;NVar 905])].
Definition transformed_input:=[next(NVar 905);napps(NVar 906)[NVar 911;NVar 916];
 napps(NVar 908)[NVar 911;NVar 916;NVar 912]].
Definition transform_type:=close(npis parameters(nArrow(K(NVar 900)(NVar 904))
 (K(NVar 900)(NVar 904))))eq_refl.
Definition transform:=close(nlams(parameters++[(913,K(NVar 900)(NVar 904))]++
 input_fields(NVar 904))(napps(NVar 913)transformed_input))eq_refl.
Theorem continuation_sorted:Typed ε continuation_family continuation_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem transform_type_sorted:Typed ε transform_type(𝓤 8).
Proof. RkCheck.certify_with 8192. Qed.
Theorem transform_typed:Typed ε transform transform_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  16384 transform ε transform_type 8);
 [constructor|exact transform_type_sorted|vm_compute;reflexivity].
Qed.

Definition action:=napps(NClosed transform)(map NVar[900;904;905;906;908]).
Definition loop_args:=parameters++[(0,C);(1,C);(2,Tower(NVar 0)(NVar 1));
 (913,K(NVar 900)(NVar 904))]++input_fields(NVar 904).
Definition loop_type:=close(npis loop_args(NVar 900))eq_refl.
Definition loop:=close(nlams loop_args(napps
 (napps(NClosed(iteration tower))[K(NVar 900)(NVar 904);action;
 NVar 0;NVar 1;NVar 2;NVar 913])(map NVar[911;916;912])))eq_refl.
Theorem loop_type_sorted:Typed ε loop_type(𝓤 11).
Proof. RkCheck.certify_with 16384. Qed.
Theorem loop_typed:Typed ε loop loop_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 loop ε loop_type 11);
 [constructor|exact loop_type_sorted|vm_compute;reflexivity].
Qed.

(** The same negative domain opens the same tower. Intermediate generation
    proofs stay inside the continuation transformer; only R is observed. *)
Definition finish p:=npis(supply_fields p)(nArrow(NVar 900)(NClosed Bottom)).
Definition run_args:=parameters++[(0,C);(1,D(NVar 0));
 (913,K(NVar 900)(NVar 904))]++input_fields(NVar 904)++[(903,finish(NVar 0))].
Definition run_type:=close(npis run_args(NClosed Bottom))eq_refl.
Definition run:=close(nlams run_args(NApp(NVar 1)(nlams(supply_fields(NVar 0))
 (napps(NVar 903)(map NVar[20;21;22;23;24;25;26]++
 [napps(NClosed loop)(map NVar[900;904;905;906;908;20;22;26;913;911;916;912])])))))eq_refl.
Theorem run_type_sorted:Typed ε run_type(𝓤 13).
Proof. RkCheck.certify_with 32768. Qed.
Theorem run_typed:Typed ε run run_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536 run ε run_type 13);
 [constructor|exact run_type_sorted|vm_compute;reflexivity].
Qed.
End PositiveNormalizationNativeContinuation.
Print Assumptions PositiveNormalizationNativeContinuation.continuation_sorted.
Print Assumptions PositiveNormalizationNativeContinuation.transform_typed.
Print Assumptions PositiveNormalizationNativeContinuation.loop_typed.
Print Assumptions PositiveNormalizationNativeContinuation.run_typed.
