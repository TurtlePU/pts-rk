(** The resource domain's actual consumer, and an exact-rank state for a
    coded operational invariant. The transition and its ONE-STEP invariant
    proof are parameters of this general library, not a source soundness
    assumption or an addition to D. Instantiating them remains separate. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectREval.
From PTSrk.SelfConsistency Require Import ResourceSourceLiftBinary
 PositiveNormalizationNativeTower PositiveNormalizationNativeTowerOrder
 PositiveNormalizationNativeTowerSupply PositiveNormalizationNativeTowerIteration
 SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTowerConsumer.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerOrder.PositiveNormalizationNativeTowerOrder
 PositiveNormalizationNativeTowerSupply.PositiveNormalizationNativeTowerSupply
 PositiveNormalizationNativeTowerIteration.PositiveNormalizationNativeTowerIteration.

Definition consumer X p:=npis(supply_fields p)(nArrow X bottom).
Definition run_args:=[(900,NSort 7);(901,nArrow(NVar 900)(NVar 900));
 (0,C);(1,D(NVar 0));(902,NVar 900);(903,consumer(NVar 900)(NVar 0))].
Definition run_type:=close(npis run_args bottom)eq_refl.
Definition run:=close(nlams run_args
 (NApp(NVar 1)(nlams(supply_fields(NVar 0))
 (napps(NVar 903)(map NVar[20;21;22;23;24;25;26]++
 [napps(NClosed(iteration tower))(map NVar[900;901;20;22;26;902])])))))eq_refl.
Theorem run_type_sorted:Typed ε run_type(𝓤 13).
Proof. RkCheck.certify_with 16384. Qed.
Theorem run_typed:Typed ε run run_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 run ε run_type 13);
 [constructor|exact run_type_sorted|vm_compute;reflexivity].
Qed.

(** A CPS pair of a raw code and an independent U4 invariant has rank U7
    when its observation type is U6. Mapping the pair needs no high-rank
    elimination. Raw generation of rank U6 is not silently packed into it. *)
Definition invariant:=nArrow C(NSort 4).
Definition state_body P:=NPi 910(NSort 6)
 (nArrow(npis[(911,C);(912,NApp P(NVar 911))](NVar 910))(NVar 910)).
Definition state:=close(NLam 904 invariant(state_body(NVar 904)))eq_refl.
Definition State P:=NApp(NClosed state)P.
Definition state_type:=close(nArrow invariant(NSort 7))eq_refl.
Definition state_intro_type:=close(npis[(904,invariant);(911,C);(912,NApp(NVar 904)(NVar 911))]
 (State(NVar 904)))eq_refl.
Definition state_intro:=close(nlams[(904,invariant);(911,C);(912,NApp(NVar 904)(NVar 911));
 (910,NSort 6);(913,npis[(914,C);(915,NApp(NVar 904)(NVar 914))](NVar 910))]
 (napps(NVar 913)[NVar 911;NVar 912]))eq_refl.
Definition preservation:=npis[(911,C);(912,NApp(NVar 904)(NVar 911))]
 (NApp(NVar 904)(NApp(NVar 905)(NVar 911))).
Definition map_args:=[(904,invariant);(905,nArrow C C);(906,preservation)].
Definition state_map_type:=close(npis map_args(nArrow(State(NVar 904))(State(NVar 904))))eq_refl.
Definition state_map:=close(nlams(map_args++[(907,State(NVar 904));(910,NSort 6);
 (913,npis[(914,C);(915,NApp(NVar 904)(NVar 914))](NVar 910))])
 (napps(NVar 907)[NVar 910;nlams[(911,C);(912,NApp(NVar 904)(NVar 911))]
 (napps(NVar 913)[NApp(NVar 905)(NVar 911);napps(NVar 906)[NVar 911;NVar 912]])]))eq_refl.
Theorem state_sorted:Typed ε state state_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem state_intro_typed:Typed ε state_intro state_intro_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem state_map_typed:Typed ε state_map state_map_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition loop_args:=map_args++[(0,C);(1,C);(2,Tower(NVar 0)(NVar 1));
 (907,State(NVar 904))].
Definition loop_type:=close(npis loop_args(State(NVar 904)))eq_refl.
Definition loop:=close(nlams loop_args(napps(NClosed(iteration tower))
 [State(NVar 904);napps(NClosed state_map)(map NVar[904;905;906]);
 NVar 0;NVar 1;NVar 2;NVar 907]))eq_refl.
Theorem loop_type_sorted:Typed ε loop_type(𝓤 11).
Proof. RkCheck.certify_with 8192. Qed.
Theorem loop_typed:Typed ε loop loop_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 loop ε loop_type 11);
 [constructor|exact loop_type_sorted|vm_compute;reflexivity].
Qed.

Definition run_state_args:=map_args++[(0,C);(1,D(NVar 0));
 (907,State(NVar 904));(903,consumer(State(NVar 904))(NVar 0))].
Definition run_state_type:=close(npis run_state_args bottom)eq_refl.
Definition run_state:=close(nlams run_state_args(napps(NClosed run)
 [State(NVar 904);napps(NClosed state_map)(map NVar[904;905;906]);
 NVar 0;NVar 1;NVar 907;NVar 903]))eq_refl.
Theorem run_state_type_sorted:Typed ε run_state_type(𝓤 13).
Proof. RkCheck.certify_with 16384. Qed.
Theorem run_state_typed:Typed ε run_state run_state_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 run_state ε run_state_type 13);
 [constructor|exact run_state_type_sorted|vm_compute;reflexivity].
Qed.

Definition restricted_args:=[(900,NSort 7);(901,nArrow(NVar 900)(NVar 900));
 (0,C);(1,C);(2,NLe(NVar 0)(NVar 1));(3,D(NVar 1));
 (902,NVar 900);(903,consumer(NVar 900)(NVar 0))].
Definition restricted_type:=close(npis restricted_args bottom)eq_refl.
Definition restricted:=close(nlams restricted_args(napps(NClosed run)
 [NVar 900;NVar 901;NVar 0;napps(NClosed restrict)(map NVar[0;1;2;3]);
 NVar 902;NVar 903]))eq_refl.
Theorem restricted_type_sorted:Typed ε restricted_type(𝓤 13).
Proof. RkCheck.certify_with 16384. Qed.
Theorem restricted_typed:Typed ε restricted restricted_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 restricted ε restricted_type 13);
 [constructor|exact restricted_type_sorted|vm_compute;reflexivity].
Qed.

Definition map_law_args:=map_args++[(911,C);(912,NApp(NVar 904)(NVar 911))].
Definition map_left:=close(nlams map_law_args(napps(NClosed state_map)
 [NVar 904;NVar 905;NVar 906;napps(NClosed state_intro)(map NVar[904;911;912])]))eq_refl.
Definition map_right:=close(nlams map_law_args(napps(NClosed state_intro)
 [NVar 904;NApp(NVar 905)(NVar 911);napps(NVar 906)(map NVar[911;912])]))eq_refl.
Theorem state_map_beta:map_left =ᵝ map_right.
Proof. apply(RkEval.convert_equal_sound 8192);vm_compute;reflexivity. Qed.
End PositiveNormalizationNativeTowerConsumer.
Print Assumptions PositiveNormalizationNativeTowerConsumer.run_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.state_sorted.
Print Assumptions PositiveNormalizationNativeTowerConsumer.state_intro_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.state_map_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.loop_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.run_state_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.restricted_typed.
Print Assumptions PositiveNormalizationNativeTowerConsumer.state_map_beta.
