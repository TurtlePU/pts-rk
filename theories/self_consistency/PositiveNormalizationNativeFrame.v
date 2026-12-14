(** The actual lambda-return continuation: independent substitution and child
    checking traces construct checking at the computed output code. Boolean
    truth is transported separately at rank one. Child traces may reject;
    neither output checking nor output validity is an input field. Availability
    and safety of the completed recursive substitution are separate work. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationNativeTrace
  PositiveNormalizationNativeValidity PositiveNormalizationFrameCode
  BranchingCarrierValidity SortedLambdaCheck.
Import ListNotations.

Module PositiveNormalizationNativeFrame.
Import CommonCodes Core PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.

(** Ann, body, argument, literal substitution result, and three certificates. *)
Definition inputs := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,C);(6,C);
 (7,B);(8,B);(9,B);
 (10,ResourceSourceSubstitution.ResourceSourceSubstitution.Subst
    (Atom NZero)(NVar 2)(NVar 1)(NVar 3));
 (11,N(NVar 0)(NVar 4)(NVar 7));
 (12,N(NVar 2)(NVar 5)(NVar 8));
 (13,N(NVar 3)(NVar 6)(NVar 9))].
Definition source := Binary TApp(Binary TLam(NVar 0)(NVar 1))(NVar 2).
Definition computed_output := napps
 (NClosed PositiveNormalizationFrameCode.PositiveNormalizationFrameCode.frame)
 [NVar 4;NVar 5;NVar 6].
Definition answer := And(And(NVar 7)(NVar 8))(NVar 9).
Definition beta_trace := napps(NClosed(constructor w_beta))
 [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NVar 5;NVar 7;NVar 8;
  NVar 10;NVar 11;NVar 12].
Definition completion_type := close(npis inputs(N source computed_output answer))eq_refl.
Definition completion := close(nlams inputs
 (napps(NClosed(constructor n_expand))
   [source;Binary SContract(NVar 4)(NVar 5);NVar 3;NVar 6;
    And(NVar 7)(NVar 8);NVar 9;beta_trace;NVar 13]))eq_refl.

Theorem completion_type_sorted : Typed ε completion_type(𝓤 17).
Proof. RkCheck.certify_with 16384. Qed.
Theorem completion_typed : Typed ε completion completion_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
   32768 completion ε completion_type 17);
 [constructor|exact completion_type_sorted|vm_compute;reflexivity].
Qed.

Definition Holds b := BranchingCarrier.BranchingCarrier.Holds b.
Definition check_guard t d b h := napps
 (NClosed(PositiveNormalizationNativeValidity.PositiveNormalizationNativeValidity.guard KN))
 [t;d;b;h].
Definition ann_guard := check_guard(NVar 0)(NVar 4)(NVar 7)(NVar 11).
Definition arg_guard := check_guard(NVar 2)(NVar 5)(NVar 8)(NVar 12).
Definition child_guard := check_guard(NVar 3)(NVar 6)(NVar 9)(NVar 13).
Definition and_guard := napps
 (NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)
 [NVar 7;ann_guard;NVar 8;arg_guard].
Definition join b cb c cc hb hc := napps
 (NClosed BranchingCarrierValidity.BranchingCarrierValidity.intro)[b;cb;c;cc;hb;hc].
Definition validity_inputs := inputs ++
 [(20,Holds(NVar 7));(21,Holds(NVar 8));(22,Holds(NVar 9))].
Definition validity_type := close(npis validity_inputs(Holds answer))eq_refl.
Definition validity := close(nlams validity_inputs
 (join(And(NVar 7)(NVar 8))and_guard(NVar 9)child_guard
   (join(NVar 7)ann_guard(NVar 8)arg_guard(NVar 20)(NVar 21))(NVar 22)))eq_refl.
Theorem validity_type_sorted : Typed ε validity_type(𝓤 17).
Proof. RkCheck.certify_with 16384. Qed.
Theorem validity_typed : Typed ε validity validity_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
   32768 validity ε validity_type 17);
 [constructor|exact validity_type_sorted|vm_compute;reflexivity].
Qed.

End PositiveNormalizationNativeFrame.
Print Assumptions PositiveNormalizationNativeFrame.completion_typed.
Print Assumptions PositiveNormalizationNativeFrame.validity_typed.
