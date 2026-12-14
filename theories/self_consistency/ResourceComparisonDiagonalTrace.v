(** Diagonal execution constructs the existing four-index comparison trace.
    Its Boolean index remains the actual old compare program. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonDiagonal
  NamedInstantiation NamedAbstraction NamedTemplates SortedLambdaCheck.
Import ListNotations.
Module ResourceComparisonDiagonalTrace.
Import CommonCodes Core Structural.
Import ResourceComparisonOperations.ResourceComparisonOperations.
Import ResourceComparisonDiagonal.ResourceComparisonDiagonal.
Definition args_from d := diagonal_indices++[(5,napps d[NVar 0;NVar 2])].
Definition consumer_args := args_from(NClosed diagonal).
Definition target tr x z := napps tr[x;x;z;Result x z].
Definition type_template d tr := npis(args_from d)(target tr(NVar 0)(NVar 2)).
Definition comparison_trace_type := close
  (type_template(NClosed diagonal)(NClosed trace))eq_refl.
Definition builder d := NLam 91(NClosed trace_type)(type_template d(NVar 91)).
Definition builder_type := Arrow trace_type(𝓤 8).
Definition open_builder : Term nat 1 :=
  match assemble(builder(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_builder_typed : Typed(ε & diagonal_type)open_builder(lift_closed builder_type).
Proof. RkCheck.certify_with 2048. Qed.
Definition closed_builder := close(builder(NClosed diagonal))eq_refl.
Lemma closed_builder_typed : Typed ε closed_builder builder_type.
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
   (builder(NVar 90))90 diagonal diagonal_type open_builder builder_type);
   [reflexivity|reflexivity|exact diagonal_sorted|exact open_builder_typed].
Qed.
Lemma builder_beta : app closed_builder trace ↠ᵝ comparison_trace_type.
Proof.
 eapply(NamedAbstraction.NamedAbstraction.named_application_steps
   0(NamedTemplates.NamedTemplates.names [])91(NClosed trace_type)
   (type_template(NClosed diagonal)(NVar 91))).
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - rewrite <-(lift_closed_zero trace)at 1.
   rewrite <-NamedTemplates.NamedTemplates.evaluate_substitute_named.
   apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem comparison_trace_type_sorted : Typed ε comparison_trace_type(𝓤 8).
Proof.
 eapply subject_reduction';[eapply arrow_application;
   [exact closed_builder_typed|exact trace_sorted]|constructor|exact builder_beta].
Qed.
Definition trace_motive := nlams[(601,C);(603,Zip(NVar 601)(NVar 601))]
  (At(NVar 601)(NVar 601)(NVar 603)(Result(NVar 601)(NVar 603))).
Definition trace_atom t := napps(NVar(300+IC.tag_number t))
  [NClosed(BC.atom t);NClosed(BC.gen_atom t)].
Definition trace_pair := nlams(diagonal_pair_data++
  [(605,At(NVar 601)(NVar 601)(NVar 603)(Result(NVar 601)(NVar 603)));
   (606,At(NVar 602)(NVar 602)(NVar 604)(Result(NVar 602)(NVar 604)))])
  (napps(NVar 500)[NVar 601;NVar 602;NVar 601;NVar 602;
    NVar 603;NVar 604;Result(NVar 601)(NVar 603);Result(NVar 602)(NVar 604);
    NVar 605;NVar 606]).
Definition comparison_trace := close(nlams(consumer_args++fields)
  (napps(NVar 5)([trace_motive]++map trace_atom IC.tags++[trace_pair])))eq_refl.
Theorem comparison_trace_typed : Typed ε comparison_trace comparison_trace_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096
   comparison_trace ε comparison_trace_type 8);
   [constructor|exact comparison_trace_type_sorted|].
 vm_compute;reflexivity.
Qed.
End ResourceComparisonDiagonalTrace.
Print Assumptions ResourceComparisonDiagonalTrace.comparison_trace_typed.
