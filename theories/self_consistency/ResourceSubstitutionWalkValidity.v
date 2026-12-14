(** One joint fold constructs every residual guard and forwards the SAME U1
    validity predicate.  [needs] contains the consumed independent replacement
    residuals.  Its validity is an input; target validity is a conclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionWalk
  ResourceSubstitutionWalkResidual ResourceAnalysisValidity
  ResourceAnalysisValidityTypes ResourceComparisonGuards NamedBeta
  NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceSubstitutionWalkValidity.
Import CommonCodes Core Structural.
Module W := ResourceSubstitutionWalk.ResourceSubstitutionWalk.
Module R := ResourceSubstitutionWalkResidual.ResourceSubstitutionWalkResidual.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module GT := GuardedTables.GuardedTables.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module LC := ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.
Module CMP := ResourceComparisonOperations.ResourceComparisonOperations.
Module SS := ResourceSourceSubstitution.ResourceSourceSubstitution.
Module SL := ResourceSourceLift.ResourceSourceLift.
Module AV := ResourceAnalysisValidity.ResourceAnalysisValidity.
Module VT := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.
Module CG := ResourceComparisonGuards.ResourceComparisonGuards.
Module NT := NamedTemplates.NamedTemplates.

Definition motive := nlams W.indices(R.Bundle(NVar 14)(NVar 15)(NVar 16)).
Definition case_body analysis_guard comparison_guard type_guard r := match r with
|W.constant=>napps(NClosed R.identical)[E.Leaf(NVar 45);
 napps comparison_guard[NVar 42;NVar 0;NVar 44;NVar 45;NVar 47]]
|W.selected=>napps(NClosed R.selected)
 [E.Leaf(T.Check true(NVar 42));NVar 47;
  napps type_guard[NVar 42;NVar 49];
  napps analysis_guard[NVar 0;NVar 1;NVar 43;NVar 45;NVar 42;NVar 47;NVar 52]]
|W.other=>napps(NClosed R.identical)[E.Leaf(T.Check true(NVar 44));
 napps type_guard[NVar 44;NVar 47]]
|W.abstraction=>NVar 65
|W.application=>napps(NClosed(R.combine false))
 [NVar 60;NVar 61;NVar 62;NVar 65;NVar 66;NVar 67;
  GT.T;R.TrueCan;NVar 70;NVar 71]
|W.nil=>napps(NClosed R.identical)[E.True;R.TrueCan]
|W.cons=>napps(NClosed(R.combine true))
 [NVar 59;NVar 60;NVar 61;NVar 64;NVar 65;NVar 66;NVar 70;
  napps comparison_guard[NVar 58;NVar 44;NVar 69;NVar 70;NVar 73];NVar 71;NVar 72]
end.
Definition case chain analysis trace substitution lifting ag cg tg r :=
 nlams(W.args_from chain analysis trace substitution lifting motive motive r)
 (case_body ag cg tg r).
Definition inputs_from graph := W.globals++W.indices++
 [(17,napps graph(map NVar[0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16]))].
Definition type_template graph := npis(inputs_from graph)
 (R.Bundle(NVar 14)(NVar 15)(NVar 16)).
Definition term_template arguments chain analysis trace substitution lifting ag cg tg :=
 nlams(inputs_from(W.graph_template arguments chain analysis trace substitution lifting))
 (napps(NVar 17)([motive;motive]++
  map(case chain analysis trace substitution lifting ag cg tg)W.rules)).
Definition parameters := [(90,NClosed LC.family_type);(91,NClosed N.graph_type);
 (92,NClosed CMP.trace_type);(93,NClosed SS.substitution_type);
 (94,NClosed W.lifting_type);(95,VT.type_template(NVar 91));
 (96,CG.type_template(NVar 92));(97,NClosed(T.checker_guard_type true))].
Definition parameter_values := [LC.family;N.graph false;CMP.trace;SS.substitution;
 SL.lifting;AV.guard false;CG.guard;T.checker_guard true].
Definition parameter_environment := NT.update(NT.update(NT.update(NT.update
 (NT.update(NT.update(NT.update(NT.update(NT.names [])90 LC.family)
 91(N.graph false))92 CMP.trace)93 SS.substitution)94 SL.lifting)
 95(AV.guard false))96 CG.guard)97(T.checker_guard true).
Definition generic_type arguments := close(npis parameters
 (type_template(W.graph_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94))))
 (ltac:(destruct arguments;reflexivity)).
Definition generic_term arguments := close(nlams parameters
 (term_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)
  (NVar 95)(NVar 96)(NVar 97)))
 (ltac:(destruct arguments;reflexivity)).
Theorem generic_type_sorted arguments : Typed ε(generic_type arguments)(𝓤 19).
Proof. destruct arguments;RkCheck.certify_with 8192. Qed.
Theorem generic_term_typed arguments : Typed ε(generic_term arguments)(generic_type arguments).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 16384
  (generic_term arguments)ε(generic_type arguments)19).
 - constructor.
 - apply generic_type_sorted.
 - destruct arguments;vm_compute;reflexivity.
Qed.

Definition bundle_type arguments := close(type_template(NClosed(W.graph arguments)))eq_refl.
Definition open_type : Term nat 1 := match assemble(type_template(NVar 98))[98]
 with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & W.graph_type)open_type(𝓤 19).
Proof. RkCheck.certify_with 2048. Qed.
Theorem bundle_type_sorted arguments : Typed ε(bundle_type arguments)(𝓤 19).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
  (type_template(NVar 98))98(W.graph arguments)W.graph_type open_type(𝓤 19));
  [reflexivity|apply NT.close_evaluate|apply W.graph_sorted|exact open_type_sorted].
Qed.
Lemma evaluate_update_closed t x c(e:NT.environment 0) :
 NT.evaluate t(NT.update e x c)=NT.evaluate(NT.substitute_named x c t)e.
Proof. rewrite NT.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NT.names [])
 parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=LC.family_type).
 - cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
 - exact LC.family_sorted.
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=N.graph_type).
   + cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
   + exact(N.graph_sorted false).
   + eapply NamedBeta.NamedBeta.named_spine_cons with(U:=CMP.trace_type).
     * cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
     * exact CMP.trace_sorted.
     * eapply NamedBeta.NamedBeta.named_spine_cons with(U:=SS.substitution_type).
       -- cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
       -- exact SS.substitution_sorted.
       -- eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.lifting_type).
          ++ cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
          ++ exact SL.lifting_sorted.
          ++ eapply NamedBeta.NamedBeta.named_spine_cons with(U:=AV.guard_type false).
             ** rewrite !evaluate_update_closed;apply NT.close_evaluate.
             ** exact(AV.guard_typed false).
             ** eapply NamedBeta.NamedBeta.named_spine_cons with(U:=CG.guard_type).
                --- rewrite !evaluate_update_closed;apply NT.close_evaluate.
                --- exact CG.guard_typed.
                --- eapply NamedBeta.NamedBeta.named_spine_cons with(U:=T.checker_guard_type true).
                    +++ cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
                    +++ exact(T.checker_guard_typed true).
                    +++ constructor.
Qed.
Lemma type_hole arguments chain analysis trace substitution lifting :
 type_template(W.graph_template arguments chain analysis trace substitution lifting)=
 NT.plug 98(W.graph_template arguments chain analysis trace substitution lifting)
 (type_template(NVar 98)).
Proof. reflexivity. Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1,IHt2;reflexivity. Qed.
Lemma parameter_type_filling arguments : NT.evaluate
 (type_template(W.graph_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)))
 parameter_environment=Some(bundle_type arguments).
Proof.
 destruct arguments;unfold parameter_environment;rewrite !evaluate_update_closed;
 lazymatch goal with |- _=Some(bundle_type ?a)=>
  change(NT.evaluate(type_template(W.graph_template a(NClosed LC.family)
   (NClosed(N.graph false))(NClosed CMP.trace)(NClosed SS.substitution)(NClosed SL.lifting)))
   (NT.names [])=Some(bundle_type a));
  rewrite type_hole;
  rewrite(NT.plug_congruence _ 98 _ (NClosed(W.graph a))(W.graph_inline a));
  rewrite plug_closed;apply NT.close_evaluate
 end.
Qed.
Definition bundle arguments := NamedBeta.NamedBeta.apply_spine(generic_term arguments)parameter_values.
Theorem bundle_typed arguments : Typed ε(bundle arguments)(bundle_type arguments).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=parameters)(e:=NT.names [])
  (F:=generic_type arguments)
  (body:=type_template(W.graph_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94))).
 - exact parameter_spine.
 - destruct arguments;apply NT.close_evaluate.
 - apply parameter_type_filling.
 - apply generic_term_typed.
Qed.

(** The native bundle exports three derived guards and the requested map.
    No classifier equality or desired output is supplied to these projections. *)
Definition projection_type_template which graph := npis(inputs_from graph)
 (match which with 0=>R.Can(NVar 14)|1=>R.Can(NVar 15)|2=>R.Can(NVar 16)
  |_=>R.Map(NVar 14)(NVar 15)(NVar 16)end).
Definition projection_term_template which graph operation := nlams(inputs_from graph)
 (napps(NClosed(R.extract which))[NVar 14;NVar 15;NVar 16;
  napps operation(map NVar[0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17])]).
Definition projection_parameters := [(98,NClosed W.graph_type);(99,type_template(NVar 98))].
Definition projection_generic_type which := close(npis projection_parameters
 (projection_type_template which(NVar 98)))
 (ltac:(destruct which as[|[|[|which]]];reflexivity)).
Definition projection_generic which := close(nlams projection_parameters
 (projection_term_template which(NVar 98)(NVar 99)))
 (ltac:(destruct which as[|[|[|which]]];reflexivity)).
Theorem projection_generic_type_sorted which : Typed ε(projection_generic_type which)(𝓤 20).
Proof. destruct which as[|[|[|which]]];RkCheck.certify_with 4096. Qed.
Theorem projection_generic_typed which : Typed ε(projection_generic which)(projection_generic_type which).
Proof. destruct which as[|[|[|which]]];RkCheck.certify_with 8192. Qed.
Definition projection_type arguments which := close
 (projection_type_template which(NClosed(W.graph arguments)))
 (ltac:(destruct which as[|[|[|which]]];reflexivity)).
Definition projection_open_type which : Term nat 1 :=
 match assemble(projection_type_template which(NVar 98))[98]
 with Some t=>t|None=>𝓤 0 end.
Lemma projection_open_type_sorted which :
 Typed(ε & W.graph_type)(projection_open_type which)(𝓤 19).
Proof. destruct which as[|[|[|which]]];RkCheck.certify_with 2048. Qed.
Theorem projection_type_sorted arguments which :
 Typed ε(projection_type arguments which)(𝓤 19).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
  (projection_type_template which(NVar 98))98(W.graph arguments)W.graph_type
  (projection_open_type which)(𝓤 19)).
 - destruct which as[|[|[|which]]];reflexivity.
 - destruct which as[|[|[|which]]];apply NT.close_evaluate.
 - apply W.graph_sorted.
 - apply projection_open_type_sorted.
Qed.
Definition projection arguments which := NamedBeta.NamedBeta.apply_spine(projection_generic which)
 [W.graph arguments;bundle arguments].
Theorem projection_typed arguments which : Typed ε(projection arguments which)(projection_type arguments which).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=projection_parameters)
  (e:=NT.names [])(F:=projection_generic_type which)
  (body:=projection_type_template which(NVar 98))
  (final:=NT.update(NT.update(NT.names [])98(W.graph arguments))99(bundle arguments)).
 - unfold projection_parameters.
   eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.graph_type).
   + cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
   + apply W.graph_sorted.
   + eapply NamedBeta.NamedBeta.named_spine_cons with(U:=bundle_type arguments).
     * rewrite evaluate_update_closed;apply NT.close_evaluate.
     * apply bundle_typed.
     * constructor.
 - destruct which as[|[|[|which]]];apply NT.close_evaluate.
 - rewrite !evaluate_update_closed;destruct which as[|[|[|which]]];apply NT.close_evaluate.
 - apply projection_generic_typed.
Qed.
Definition forward arguments := projection arguments 3.
Definition forward_type arguments := projection_type arguments 3.
Theorem forward_typed arguments : Typed ε(forward arguments)(forward_type arguments).
Proof. exact(projection_typed arguments 3). Qed.
End ResourceSubstitutionWalkValidity.
Print Assumptions ResourceSubstitutionWalkValidity.bundle_typed.
Print Assumptions ResourceSubstitutionWalkValidity.projection_typed.
Print Assumptions ResourceSubstitutionWalkValidity.forward_typed.
