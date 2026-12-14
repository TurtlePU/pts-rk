(** A concrete generated-code transition for the existing binary checker.
    Pairing with a supplied generated valid code derives BOTH preservation
    laws. The whole tower loop retains generation and returns a low-rank
    code/validity observation. This is the constructor rule, not the full
    source checker or an admission theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import BranchingCarrier BranchingCarrierValidity
 LowValidityRankPilot PositiveNormalizationNativeTower PositiveNormalizationNativeContinuation
 SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationContinuationPair.
Import CommonCodes Core BranchingCarrier.BranchingCarrier
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeContinuation.PositiveNormalizationNativeContinuation.

Definition low_validity:=close(NLam 911 C
 (nArrow(NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)(Valid(NVar 911))))eq_refl.
Definition P x:=NApp(NClosed low_validity)x.
Definition grow:=close(nlams[(930,C);(911,C);(916,G(NVar 911))]
 (Node(NVar 911)(NVar 930)))eq_refl.
Definition grow_type:=close(NPi 930 C(NClosed transition_type))eq_refl.
Definition growth:=NApp(NClosed grow)(NVar 930).
Definition grow_generation_type:=close(npis[(930,C);(931,G(NVar 930))]
 (NApp(NClosed generation_law)growth))eq_refl.
Definition grow_generation:=close(nlams[(930,C);(931,G(NVar 930));(911,C);(916,G(NVar 911))]
 (napps(NClosed gen_pair)(map NVar[911;930;916;931])))eq_refl.
Definition grow_validity_type:=close(npis[(930,C);(931,G(NVar 930));(932,P(NVar 930))]
 (napps(NClosed validity_law)[NClosed low_validity;growth]))eq_refl.
Definition grow_validity:=close(nlams[(930,C);(931,G(NVar 930));(932,P(NVar 930));
 (911,C);(916,G(NVar 911));(912,P(NVar 911));
 (933,NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)]
 (napps(NClosed BranchingCarrierValidity.BranchingCarrierValidity.valid_intro)
 [NVar 911;NVar 930;NVar 916;NVar 931;NApp(NVar 912)(NVar 933);NApp(NVar 932)(NVar 933)]))eq_refl.
Theorem low_validity_sorted:Typed ε low_validity(close invariant eq_refl).
Proof. RkCheck.certify_with 2048. Qed.
Theorem grow_typed:Typed ε grow grow_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem grow_generation_typed:Typed ε grow_generation grow_generation_type.
Proof. RkCheck.certify_with 8192. Qed.
Theorem grow_validity_type_sorted:Typed ε grow_validity_type(𝓤 7).
Proof. RkCheck.certify_with 16384. Qed.
Theorem grow_validity_typed:Typed ε grow_validity grow_validity_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  32768 grow_validity ε grow_validity_type 7);
 [constructor|exact grow_validity_type_sorted|vm_compute;reflexivity].
Qed.

(** Only the final observation discards generation. Subsequent iterations
    compose at the continuation interface before this observation is made. *)
Definition output:=close(NPi 940(NSort 5)
 (nArrow(npis[(911,C);(912,P(NVar 911))](NVar 940))(NVar 940)))eq_refl.
Definition observe_type:=close(K(NClosed output)(NClosed low_validity))eq_refl.
Definition observe:=close(nlams[(911,C);(916,G(NVar 911));(912,P(NVar 911));
 (940,NSort 5);(941,npis[(942,C);(943,P(NVar 942))](NVar 940))]
 (napps(NVar 941)[NVar 911;NVar 912]))eq_refl.
Theorem output_sorted:Typed ε output(𝓤 6).
Proof. RkCheck.certify_with 2048. Qed.
Theorem observe_typed:Typed ε observe observe_type.
Proof. RkCheck.certify_with 4096. Qed.
Definition grow_loop_args:=[(930,C);(931,G(NVar 930));(932,P(NVar 930));
 (0,C);(1,C);(2,Tower(NVar 0)(NVar 1));(911,C);(916,G(NVar 911));(912,P(NVar 911))].
Definition grow_loop_type:=close(npis grow_loop_args(NClosed output))eq_refl.
Definition grow_loop:=close(nlams grow_loop_args(napps(NClosed loop)
 [NClosed output;NClosed low_validity;growth;
 napps(NClosed grow_generation)(map NVar[930;931]);
 napps(NClosed grow_validity)(map NVar[930;931;932]);
 NVar 0;NVar 1;NVar 2;NClosed observe;NVar 911;NVar 916;NVar 912]))eq_refl.
Theorem grow_loop_type_sorted:Typed ε grow_loop_type(𝓤 11).
Proof. RkCheck.certify_with 32768. Qed.
Theorem grow_loop_typed:Typed ε grow_loop grow_loop_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536 grow_loop ε grow_loop_type 11);
 [constructor|exact grow_loop_type_sorted|vm_compute;reflexivity].
Qed.
End PositiveNormalizationContinuationPair.
Print Assumptions PositiveNormalizationContinuationPair.low_validity_sorted.
Print Assumptions PositiveNormalizationContinuationPair.grow_typed.
Print Assumptions PositiveNormalizationContinuationPair.grow_generation_typed.
Print Assumptions PositiveNormalizationContinuationPair.grow_validity_typed.
Print Assumptions PositiveNormalizationContinuationPair.output_sorted.
Print Assumptions PositiveNormalizationContinuationPair.observe_typed.
Print Assumptions PositiveNormalizationContinuationPair.grow_loop_typed.
