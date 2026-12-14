(** A concrete boundary of re-entry from the unchanged low-validity interface.
    Even in the well-formed context h:Bottom, no residual and native Analysis
    can assign the constant certificate its mismatched arrow classifier.
    This does not refute standard accepted-input substitution or alternatives
    carrying independently justified stronger source evidence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes LowValidityBoundary
 ResourceAnalysisIndexSeparation ResourceSubstitutionLowValidityExample NamedBeta.
Import ListNotations.

Module ResourceSubstitutionReentryBoundary.
Import CommonCodes Core Structural.

Definition selected := BranchingCarrier.BranchingCarrier.quote(encode_nat 0).
Definition wrong_at {n}(e:Term nat n) := NamedBeta.NamedBeta.apply_spine
 (lift_closed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 [lift_closed selected;
  lift_closed(BranchingCarrier.BranchingCarrier.quote
   (encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement));
  lift_closed(BranchingCarrier.BranchingCarrier.quote(ResourceTyping.ResourceTyping.rconst));
  lift_closed(BranchingCarrier.BranchingCarrier.quote
   (ResourceContextOperations.ResourceContextOperations.encode_context []));
  lift_closed(BranchingCarrier.BranchingCarrier.quote
   ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier);e].

Lemma wrong_at_standard e : @wrong_at 0 e =
 ResourceAnalysisRealization.ResourceAnalysisRealization.AnalysisAt
  0(encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement)
  ResourceTyping.ResourceTyping.rconst []
  ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier e.
Proof. unfold wrong_at; rewrite !lift_closed_zero; reflexivity. Qed.
Lemma wrong_at_rename {m n}(rho:Fin m->Fin n)e :
 rename rho(wrong_at e)=wrong_at(rename rho e).
Proof.
 unfold wrong_at; cbn[NamedBeta.NamedBeta.apply_spine];
 rewrite !rename_application,!rename_lift_closed; reflexivity.
Qed.

Definition separator_environment {n}(X e h:Term nat n) :=
 NamedTemplates.NamedTemplates.update
  (NamedTemplates.NamedTemplates.update
   (NamedTemplates.NamedTemplates.update
    (NamedTemplates.NamedTemplates.update(fun _=>None)0(lift_closed selected))90 X)91 e)92 h.
Lemma separator_application {n}(G:Ctx nat n)X e h :
 Typed G X(𝓤 4) ->
 Typed G e(lift_closed InternalComparisonFolds.InternalComparisonFolds.expression) ->
 Typed G h(wrong_at e) ->
 Typed G (NamedBeta.NamedBeta.apply_spine
  (lift_closed ResourceAnalysisIndexSeparation.ResourceAnalysisIndexSeparation.separator)
  [lift_closed selected;X;e;h]) X.
Proof.
 intros HX He Hh.
 eapply NamedBeta.NamedBeta.named_spine_application with
 (fields:=ResourceAnalysisIndexSeparation.ResourceAnalysisIndexSeparation.parameters)
 (e:=fun _=>None)(final:=separator_environment X e h)
 (body:=NVar 90)
 (F:=lift_closed ResourceAnalysisIndexSeparation.ResourceAnalysisIndexSeparation.separator_type).
 - unfold ResourceAnalysisIndexSeparation.ResourceAnalysisIndexSeparation.parameters,
    separator_environment.
   eapply NamedBeta.NamedBeta.named_spine_cons with
    (U:=lift_closed BranchingCarrier.BranchingCarrier.carrier).
   + reflexivity.
   + apply lift_closed_typed;apply BranchingCarrier.BranchingCarrier.quote_typed.
   + eapply NamedBeta.NamedBeta.named_spine_cons with(U:=𝓤 4).
     * reflexivity.
     * exact HX.
     * eapply NamedBeta.NamedBeta.named_spine_cons with
       (U:=lift_closed InternalComparisonFolds.InternalComparisonFolds.expression).
       -- reflexivity.
       -- exact He.
       -- eapply NamedBeta.NamedBeta.named_spine_cons with(U:=wrong_at e).
          ++ reflexivity.
          ++ exact Hh.
          ++ constructor.
 - apply NamedTemplates.NamedTemplates.evaluate_close.
 - reflexivity.
 - apply lift_closed_typed;exact ResourceAnalysisIndexSeparation.ResourceAnalysisIndexSeparation.separator_typed.
Qed.

Lemma insert_type_parameter t T : Typed(ε & Bottom)t T ->
 Typed(LowValidityBoundary.LowValidityBoundary.boundary_context 4)
  (rename(@Context.wr 1 0)t)(rename(@Context.wr 1 0)T).
Proof. exact(weakening_strong 1 RankSorts t T (𝓤 4)). Qed.

Theorem wrong_analysis_absent (e h:Term nat 1) :
 Typed(ε & Bottom)e(lift_closed InternalComparisonFolds.InternalComparisonFolds.expression) ->
 ~Typed(ε & Bottom)h(wrong_at e).
Proof.
 intros He Hh.
 pose proof(insert_type_parameter _ _ He)as He'.
 pose proof(insert_type_parameter _ _ Hh)as Hh'.
 rewrite rename_lift_closed in He';rewrite wrong_at_rename in Hh'.
 pose proof(separator_application _ LowValidityBoundary.LowValidityBoundary.target
  (rename(@Context.wr 1 0)e)(rename(@Context.wr 1 0)h)
  (LowValidityBoundary.LowValidityBoundary.target_sorted 4)He' Hh')as H.
 eapply(LowValidityBoundary.LowValidityBoundary.high_target_absent 4);[lia|exact H].
Qed.

(** All source evidence exists natively and low validity is inhabited in
    this open context, while EVERY candidate residual and target Analysis
    is excluded there. No target residual is fixed to simplify the result. *)
Theorem source_valid_without_reentry : exists p source_graph scope,
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε source_graph(ResourceAnalysisRealization.ResourceAnalysisRealization.AnalysisAt
  0(encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source)
  ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.proof []
  ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier p) /\
 Typed ε scope(ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt 0
  (encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source)) /\
 Typed(ε & Bottom)(var fzero)
  (lift_closed(ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p)) /\
 (forall (e h:Term nat 1),
  Typed(ε & Bottom)e(lift_closed InternalComparisonFolds.InternalComparisonFolds.expression) ->
  ~Typed(ε & Bottom)h(wrong_at e)).
Proof.
 destruct ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source_native_realized
  as[p[h[scope[Hp[Hh[Hs He]]]]]].
 exists p,h,scope;repeat split;auto.
 - apply ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.false_residual_valid_in_bottom;assumption.
 - exact wrong_analysis_absent.
Qed.
End ResourceSubstitutionReentryBoundary.
Print Assumptions ResourceSubstitutionReentryBoundary.wrong_analysis_absent.
Print Assumptions ResourceSubstitutionReentryBoundary.source_valid_without_reentry.
