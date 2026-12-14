(** Empty-arrow comparison wrapping. The child Boolean is retained literally;
    no arbitrary trace is identified with a comparator execution. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceComparisonRealization ResourceComparisonPairConstructors
 ResourceAnalysisEraseNative SortedLambdaCheck NamedTemplates NamedBeta NamedInstantiation.
Import ListNotations.
Module ResourceComparisonArrow.
Import CommonCodes Core Structural.

Definition EmptyArrow x := BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom TPi))(BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))x).
Definition fixed_zip t := ResourceComparisonOperations.ResourceComparisonOperations.AtomZip t(NClosed(BranchingCarrier.BranchingCarrier.atom t)).
Definition fixed_result t := ResourceComparisonOperations.ResourceComparisonOperations.Test t(NClosed(BranchingCarrier.BranchingCarrier.atom t)).
Definition wrapped_zip x y z :=
 ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NClosed(BranchingCarrier.BranchingCarrier.atom TPi))(BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))x)
 (NClosed(BranchingCarrier.BranchingCarrier.atom TPi))(BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))y)
 (fixed_zip TPi)(ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))x(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))y(fixed_zip GEmpty)z).
Definition wrapped_result b := ResourceComparisonOperations.ResourceComparisonOperations.And(fixed_result TPi)(ResourceComparisonOperations.ResourceComparisonOperations.And(fixed_result GEmpty)b).
Definition inputs_from tr := ResourceComparisonOperations.ResourceComparisonOperations.indices++[(4,napps tr(map NVar[0;1;2;3]))].
Definition inputs := inputs_from(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace).
Definition conclusion tr := napps tr
 [EmptyArrow(NVar 0);EmptyArrow(NVar 1);wrapped_zip(NVar 0)(NVar 1)(NVar 2);wrapped_result(NVar 3)].
Definition type_template tr := npis(inputs_from tr)(conclusion tr).
Definition wrap_trace_type := close(type_template(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))eq_refl.

Definition pair_type_from tr := npis(ResourceComparisonOperations.ResourceComparisonOperations.pair_args++
 [(209,napps tr(map NVar[201;203;205;207]));(210,napps tr(map NVar[202;204;206;208]))])
 (napps tr[BranchingCarrier.BranchingCarrier.Node(NVar 201)(NVar 202);BranchingCarrier.BranchingCarrier.Node(NVar 203)(NVar 204);
 ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206);
 ResourceComparisonOperations.ResourceComparisonOperations.And(NVar 207)(NVar 208)]).
Definition atom_type_from tr t := napps tr
 [NClosed(BranchingCarrier.BranchingCarrier.atom t);NClosed(BranchingCarrier.BranchingCarrier.atom t);fixed_zip t;fixed_result t].
Definition fixed_trace t := ResourceComparisonRealization.ResourceComparisonRealization.atom_application t(BranchingCarrier.BranchingCarrier.atom t)(BranchingCarrier.BranchingCarrier.gen_atom t).
Definition fixed_trace_type t := close(atom_type_from(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)t)
 (ltac:(destruct t;reflexivity)).
Lemma fixed_trace_type_term t : fixed_trace_type t =
 ResourceComparisonRealization.ResourceComparisonRealization.TraceTerm
 (BranchingCarrier.BranchingCarrier.atom t)(BranchingCarrier.BranchingCarrier.atom t)
 (app(InternalCodeComparison.InternalCodeComparison.atom_zip t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)))
 (app(InternalCodeComparison.InternalCodeComparison.is_atom t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t))).
Proof.
 pose proof(NamedTemplates.NamedTemplates.close_evaluate
  (atom_type_from(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)t)
  (ltac:(destruct t;reflexivity)))as H.
 assert(E:NamedTemplates.NamedTemplates.evaluate
  (atom_type_from(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)t)
  (NamedTemplates.NamedTemplates.names [])=Some
   (ResourceComparisonRealization.ResourceComparisonRealization.TraceTerm
    (BranchingCarrier.BranchingCarrier.atom t)(BranchingCarrier.BranchingCarrier.atom t)
    (app(InternalCodeComparison.InternalCodeComparison.atom_zip t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t)))
    (app(InternalCodeComparison.InternalCodeComparison.is_atom t)(ResourceCarrierBridge.ResourceCarrierBridge.down_at(BranchingCarrier.BranchingCarrier.atom t))))).
 { unfold atom_type_from,fixed_zip,fixed_result;
   ResourceComparisonRealization.ResourceComparisonRealization.evaluate_result. }
 exact(f_equal(fun v:option(Term nat 0)=>match v with Some u=>u|None=>𝓤 0 end)
  (eq_trans(eq_sym H)E)).
Qed.
Lemma fixed_trace_typed t : Typed ε(fixed_trace t)(fixed_trace_type t).
Proof.
 pose proof(ResourceComparisonRealization.ResourceComparisonRealization.atom_application_typed t
  (BranchingCarrier.BranchingCarrier.atom t)(BranchingCarrier.BranchingCarrier.gen_atom t)
  (BranchingCarrier.BranchingCarrier.atom_typed t)(BranchingCarrier.BranchingCarrier.gen_atom_typed t))as H.
 exact(eq_rect _ (fun U=>Typed ε(fixed_trace t)U)H _ (eq_sym(fixed_trace_type_term t))).
Qed.

Definition body_from pp pi nil :=
 napps pp[NClosed(BranchingCarrier.BranchingCarrier.atom TPi);BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))(NVar 0);
 NClosed(BranchingCarrier.BranchingCarrier.atom TPi);BranchingCarrier.BranchingCarrier.Node(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))(NVar 1);
 fixed_zip TPi;ResourceComparisonOperations.ResourceComparisonOperations.PairZip(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))(NVar 0)(NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty))(NVar 1)(fixed_zip GEmpty)(NVar 2);
 fixed_result TPi;ResourceComparisonOperations.ResourceComparisonOperations.And(fixed_result GEmpty)(NVar 3);pi;
 napps pp[NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty);NVar 0;NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty);NVar 1;
 fixed_zip GEmpty;NVar 2;fixed_result GEmpty;NVar 3;nil;NVar 4]].
Definition term_template tr pp pi nil := nlams(inputs_from tr)(body_from pp pi nil).
Definition wrap_trace := close(term_template(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonPairConstructors.ResourceComparisonPairConstructors.pair_trace)
 (NClosed(fixed_trace TPi))(NClosed(fixed_trace GEmpty)))eq_refl.
Definition parameters := [(90,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);(91,pair_type_from(NVar 90));
 (92,atom_type_from(NVar 90)TPi);(93,atom_type_from(NVar 90)GEmpty)].
Definition parameter_values := [ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceComparisonPairConstructors.ResourceComparisonPairConstructors.pair_trace;fixed_trace TPi;fixed_trace GEmpty].
Definition generic_type := close(npis parameters(type_template(NVar 90)))eq_refl.
Definition generic_term := close(nlams parameters
 (term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)))eq_refl.
Lemma generic_type_sorted : Typed ε generic_type(𝓤 10).
Proof. RkCheck.certify_with 2048. Qed.
Lemma generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048 generic_term ε generic_type 10);
 [constructor|exact generic_type_sorted|].
 time vm_compute;reflexivity.
Qed.

Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonPairConstructors.ResourceComparisonPairConstructors.pair_trace_type);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonPairConstructors.ResourceComparisonPairConstructors.pair_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=fixed_trace_type TPi);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply fixed_trace_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=fixed_trace_type GEmpty);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply fixed_trace_typed|].
 constructor.
Qed.
Lemma parameter_type_filling : NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90))parameter_environment=Some wrap_trace_type.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd];
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling : NamedTemplates.NamedTemplates.evaluate(term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93))
 parameter_environment=Some wrap_trace.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd];
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem wrap_trace_typed : Typed ε wrap_trace wrap_trace_type.
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine generic_term parameter_values)wrap_trace_type).
 { eapply NamedBeta.NamedBeta.named_spine_application with(body:=type_template(NVar 90))(F:=generic_type);
   [exact parameter_spine|exact(NamedTemplates.NamedTemplates.close_evaluate (npis parameters(type_template(NVar 90)))eq_refl)|exact parameter_type_filling|exact generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps with(body:=term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93));
 [exact parameter_spine|exact(NamedTemplates.NamedTemplates.close_evaluate (nlams parameters(term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)))eq_refl)|exact parameter_term_filling].
Qed.
Definition open_type : Term nat 1 := match assemble(type_template(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & ResourceComparisonOperations.ResourceComparisonOperations.trace_type)open_type(𝓤 9).
Proof. RkCheck.certify_with 2048. Qed.
Theorem wrap_trace_type_sorted : Typed ε wrap_trace_type(𝓤 9).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed(type_template(NVar 90))90
 ResourceComparisonOperations.ResourceComparisonOperations.trace ResourceComparisonOperations.ResourceComparisonOperations.trace_type open_type(𝓤 9)wrap_trace_type);
 [reflexivity|apply NamedTemplates.NamedTemplates.close_evaluate|exact ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|exact open_type_sorted].
Qed.
End ResourceComparisonArrow.
Print Assumptions ResourceComparisonArrow.fixed_trace_typed.
Print Assumptions ResourceComparisonArrow.wrap_trace_typed.
Print Assumptions ResourceComparisonArrow.wrap_trace_type_sorted.

