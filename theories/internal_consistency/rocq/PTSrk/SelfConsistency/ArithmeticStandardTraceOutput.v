(** Erase the constructed trace once, preserving its literal certificate and
    exact expansion count. The original readback is part of the conclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCallEnvelope ArithmeticHeadReadbackEnvelope ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticCheckerFacts
 ArithmeticNeutralTraceOutput ArithmeticReadbackTraceErasure ArithmeticReadbackTraceProgram
 ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits ArithmeticStandardTraceBudget ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceModelSyntax ArithmeticStandardTrace.
Module ArithmeticStandardTraceOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters
 ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax ArithmeticStandardTraceModelSyntax.ArithmeticStandardTraceModelSyntax.
Definition certificate P J K n t j u d:=ArithmeticNeutralTraceOutput.point (bound P)
 (trace_limit P) J (cost_limit P) K u n t (budget j u) j u d.
Definition value P J K U n t j u d:=And (certificate P J K n t j u d)
 (ArithmeticNormalizedFacts.fact U (Succ (erasure_limit P)) ArithmeticNormalizedProgram.ReadN [n;t;d;u]).
Definition result P J K U n t j u:=BEx (Exp (ArithmeticHeadReadbackEnvelope.exponent (bound P) (budget j u)))
 (value (rename_parameters S P) (shift_term J) (shift_term K) (shift_term U)
 (shift_term n) (shift_term t) (shift_term j) (shift_term u) (Var 0)).
Lemma certificate_bounded P J K n t j u d : bounded (certificate P J K n t j u d).
Proof. apply ArithmeticNeutralTraceOutput.point_bounded. Qed.
Lemma value_bounded P J K U n t j u d : bounded (value P J K U n t j u d).
Proof. apply bounded_and;[apply certificate_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma result_bounded P J K U n t j u : bounded (result P J K U n t j u).
Proof. apply bounded_ex,value_bounded. Qed.
Lemma certificate_rename P J K n t j u d f : rename_formula f (certificate P J K n t j u d)=
 certificate (rename_parameters f P) (rename_term f J) (rename_term f K)
 (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f d).
Proof. unfold certificate;rewrite ArithmeticNeutralTraceOutput.point_rename,bound_rename,trace_limit_rename,cost_limit_rename;reflexivity. Qed.
Lemma certificate_subst P J K n t j u d f : subst_formula f (certificate P J K n t j u d)=
 certificate (subst_parameters f P) (subst_term f J) (subst_term f K)
 (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f d).
Proof. unfold certificate;rewrite ArithmeticNeutralTraceOutput.point_subst,bound_subst,trace_limit_subst,cost_limit_subst;reflexivity. Qed.
Lemma value_rename P J K U n t j u d f : rename_formula f (value P J K U n t j u d)=
 value (rename_parameters f P) (rename_term f J) (rename_term f K) (rename_term f U)
 (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f d).
Proof. unfold value;cbn [rename_formula];rewrite certificate_rename,ArithmeticNormalizedFacts.fact_rename;
 cbn [map rename_term];rewrite erasure_limit_rename;reflexivity. Qed.
Lemma value_subst P J K U n t j u d f : subst_formula f (value P J K U n t j u d)=
 value (subst_parameters f P) (subst_term f J) (subst_term f K) (subst_term f U)
 (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f d).
Proof. unfold value,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite certificate_subst,ArithmeticCheckerFacts.fact_subst;
 cbn [map subst_term];rewrite erasure_limit_subst;reflexivity. Qed.
Lemma result_rename P J K U n t j u f : rename_formula f (result P J K U n t j u)=
 result (rename_parameters f P) (rename_term f J) (rename_term f K) (rename_term f U)
 (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite value_rename,parameters_shift;
 cbn [rename_term lift_rename];rewrite ?ArithmeticHeadReadbackEnvelope.exponent_rename,?bound_rename,!rename_shift;reflexivity. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters S P)=
 rename_parameters S (subst_parameters f P).
Proof. exact (up_parameters_subst 1 P f). Qed.
Lemma result_subst P J K U n t j u f : subst_formula f (result P J K U n t j u)=
 result (subst_parameters f P) (subst_term f J) (subst_term f K) (subst_term f U)
 (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof.
 unfold result,BEx;cbn [subst_formula subst_term];rewrite value_subst,parameters_lift;
 cbn [subst_term lift_subst];rewrite ?ArithmeticHeadReadbackEnvelope.exponent_subst,?bound_subst,!lift_shift;reflexivity.
Qed.
Definition construct_value G P R T H J K U n t j u d
 (HM:derives G (point P R T H J K U)) (HD:derives G (certificate P J K n t j u d)) :
 derives G (value P J K U n t j u d).
Proof.
 apply and_intro;[exact HD|].
 eapply (ArithmeticReadbackTraceErasure.readback _ true).
 - exact (target_normal G P R T H J K U HM).
 - exact (target_erasure G P R T H J K U HM).
 - exact (target_trace G P R T H J K U HM).
 - apply extend_right.
 - apply ArithmeticDigitBounds.extend_left.
 - eapply and_left;eapply and_right;exact HD.
Defined.
Definition introduce G P J K U n t j u d (HD:derives G (value P J K U n t j u d)) :
 derives G (result P J K U n t j u).
Proof.
 apply (ex_intro _ _ d);cbn [inst subst_formula subst_term replace_zero];rewrite value_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[|exact HD].
 eapply transitive;[apply extend_right|eapply and_left;eapply and_left;exact HD].
Defined.
Definition from_trace G P R T H J K U n t j u
 (HM:derives G (point P R T H J K U))
 (HR:derives G (output (instance P R T H J K) n t j u)) : derives G (result P J K U n t j u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite point_rename in PM.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename.
 eapply introduce,construct_value;[apply under;exact PM|].
 eapply and_right;apply here.
Defined.
Definition readback G P R T H J K U n t j u
 (HO:derives G (original P)) (HM:derives G (point P R T H J K U))
 (HF:derives G (source P n t j u)) (HN:derives G (normal P n u)) :
 derives G (result P J K U n t j u).
Proof.
 eapply from_trace;[exact HM|].
 eapply ArithmeticStandardTrace.readback;[exact (ready G P R T H J K U HO HM)|exact HF|exact HN|].
 exact (accepted_budget G P n t j u HF).
Defined.
End ArithmeticStandardTraceOutput.
Print Assumptions ArithmeticStandardTraceOutput.construct_value.
Print Assumptions ArithmeticStandardTraceOutput.readback.
