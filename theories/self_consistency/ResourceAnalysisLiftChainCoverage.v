(** Standard applications of the actual chain consumers. A single literal
    residual is chosen before iteration. The source Analysis is independent;
    final Analysis and generation are conclusions, including for false
    residuals. Selected-clause integration is at standard data, not an
    extractor from arbitrary inhabitants of the selected operational graph. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisLiftChainRealization
 ResourceAnalysisLiftApplications ResourceAnalysisLiftChainEndpoints
 ResourceAnalysisLiftChainGeneration ResourceSubstitutionNativeSelectedRealization
 ResourceAnalysisScope NamedBeta NamedTemplates.
Import ListNotations.
Module ResourceAnalysisLiftChainCoverage.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.
Definition values selected k source target proof G D A p :=
 [quote(encode_nat selected);quote(encode_nat k);quote source;quote target;quote proof;
  quote(ResourceContextOperations.ResourceContextOperations.encode_context G);
  quote(ResourceContextOperations.ResourceContextOperations.encode_context D);quote A;p].
Definition AnalysisAt selected source proof G A p :=
 ResourceAnalysisLiftApplications.ResourceAnalysisLiftApplications.AnalysisAt
 (quote(encode_nat selected))(quote source)(quote proof)
 (quote(ResourceContextOperations.ResourceContextOperations.encode_context G))(quote A)p.
Definition endpoint_application selected k source target proof G D A p h base :=
 NamedBeta.NamedBeta.apply_spine ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.endpoint
 (values selected k source target proof G D A p++[h;base]).
Definition generation_application selected k source target proof G D A p h base :=
 NamedBeta.NamedBeta.apply_spine ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.generation
 (values selected k source target proof G D A p++[h;base]).
Ltac evaluate_field :=
 cbn[ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.indices
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.C
   ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.E
   ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.A
   ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.G
   BranchingCarrier.BranchingCarrier.G BranchingCarrier.BranchingCarrier.C
   ResourceExpressionValidity.ResourceExpressionValidity.E
   napps fold_left map NamedBeta.NamedBeta.apply_spine
   NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update];
 try rewrite !lift_closed_zero;reflexivity.
Ltac quote_argument :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_field|apply quote_typed|].
Ltac typed_argument H :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[evaluate_field|exact H|].
Theorem endpoint_application_typed selected k source target proof G D A p h base :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.ChainAt
  selected k source target proof G D A p) ->
 Typed ε base(AnalysisAt selected source proof G A p) ->
 Typed ε(endpoint_application selected k source target proof G D A p h base)
 (AnalysisAt selected target proof D A p).
Proof.
 intros Hp Hh Hb;unfold endpoint_application,values.
 eapply NamedBeta.NamedBeta.named_spine_application with
 (fields:=ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.inputs_from
   (NClosed ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.family)
   (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)))
 (e:=fun _=>None)
 (F:=ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.endpoint_type)
 (body:=ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.A
   (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
   (NVar 3)(NVar 6)(NVar 4)(NVar 7)(NVar 8)).
 - unfold ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.inputs_from,
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.indices;cbn[List.app].
   do 8 quote_argument;typed_argument Hp;typed_argument Hh;typed_argument Hb;constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - unfold AnalysisAt,ResourceAnalysisLiftApplications.ResourceAnalysisLiftApplications.AnalysisAt;
   evaluate_field.
 - exact ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.endpoint_typed.
Qed.
Theorem generation_application_typed selected k source target proof G D A p h base :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.ChainAt
  selected k source target proof G D A p) ->
 Typed ε base(app gen(quote source)) ->
 Typed ε(generation_application selected k source target proof G D A p h base)
 (app gen(quote target)).
Proof.
 intros Hp Hh Hb;unfold generation_application,values.
 eapply NamedBeta.NamedBeta.named_spine_application with
 (fields:=ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.inputs_from
   (NClosed ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.family))
 (e:=fun _=>None)
 (F:=ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.generation_type)
 (body:=BranchingCarrier.BranchingCarrier.G(NVar 3)).
 - unfold ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.inputs_from,
     ResourceAnalysisLiftChain.ResourceAnalysisLiftChain.indices;cbn[List.app].
   do 8 quote_argument;typed_argument Hp;typed_argument Hh;typed_argument Hb;constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - evaluate_field.
 - exact ResourceAnalysisLiftChainGeneration.ResourceAnalysisLiftChainGeneration.generation_typed.
Qed.

Definition IterationRealized selected n(u:Term nat n)q D A e :=
 exists p base,
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
  GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) /\
 Typed ε base(AnalysisAt selected(encode_term u)q D A p) /\
 forall k,exists h,
 Typed ε h(ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.ChainAt
  selected k(encode_term u)
  (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))q D
  (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p) /\
 Typed ε(endpoint_application selected k(encode_term u)
  (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))q D
  (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p h base)
  (AnalysisAt selected
   (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))q
   (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p) /\
 Typed ε(generation_application selected k(encode_term u)
  (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))q D
  (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p h
  (generation4(encode_term u)))
  (app gen(quote(encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u)))) /\
 Typed ε(ScopeRealization.ScopeRealization.scope_witness
   (ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))
  (ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt(k+n)
   (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))).

Theorem standard_iteration_realization selected n(u:Term nat n)q D A e :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u q D A e ->
 IterationRealized selected n u q D A e.
Proof.
 intro HA;destruct(ResourceAnalysisLiftUniformRealization.ResourceAnalysisLiftUniformRealization.iterated_step_realization
  selected n u q D A e HA)as[p[Hp[He Hsteps]]].
 destruct(Hsteps 0)as[edge Hedge].
 rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context_zero in Hedge.
 pose(base:=ResourceAnalysisLiftApplications.ResourceAnalysisLiftApplications.endpoint_application false
  (quote(encode_nat selected))(quote(encode_nat 0))(quote(encode_term u))
  (quote(encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term 1 u)))
  (quote q)(quote(ResourceContextOperations.ResourceContextOperations.encode_context D))
  (quote(ResourceContextOperations.ResourceContextOperations.encode_context
    (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context 1 D)))(quote A)p edge).
 assert(Hbase:Typed ε base(AnalysisAt selected(encode_term u)q D A p)).
 { unfold base,AnalysisAt;apply ResourceAnalysisLiftApplications.ResourceAnalysisLiftApplications.endpoint_application_typed;
   auto using quote_typed. }
 assert(Hchains:forall k,exists h,Typed ε h
  (ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.ChainAt selected k
   (encode_term u)(encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))
   q D(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)A p)).
 { intro k;induction k as[|k[previous Hprevious]].
   - exists(ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.zero_witness
       selected(encode_term u)q D A p).
     rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context_zero.
     now apply ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.zero_witness_typed.
   - destruct(Hsteps k)as[next Hnext].
     exists(ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.step_witness
      selected k(encode_term u)
      (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))
      (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term(S k)u))q D
      (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)
      (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context(S k)D)A p previous next).
     now apply ResourceAnalysisLiftChainRealization.ResourceAnalysisLiftChainRealization.step_witness_typed. }
 exists p,base;split;[exact Hp|];split;[exact He|];split;[exact Hbase|].
 intro k;destruct(Hchains k)as[h Hh];exists h;split;[exact Hh|].
 split;[now apply endpoint_application_typed|].
 split;[apply generation_application_typed;auto using generation4_typed|].
 apply ResourceAnalysisScope.ResourceAnalysisScope.scope_quotation_typed.
Qed.

(** The existing selected operation consumes q literally. Its semantic source
    at binder depth k is the ORIGINAL push result, identified with lift_term;
    no target Analysis is added as a premise to the native execution frame. *)
Theorem selected_iteration_realization selected k n(u:Term nat n)q D A e
 (i:Fin(S(k+n)))suffix :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u q D A e ->
 fin_number i=k ->
 @push nat k n u i=ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u /\
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i)
  (ResourceTyping.ResourceTyping.rvar A)(q::suffix)=
  ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done q[(A,q)]suffix /\
 Typed ε(ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.witness k A q suffix)
 (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.frame_term
  (quote(encode_nat k))(quote(encode_term(var i)))(quote(ResourceTyping.ResourceTyping.rvar A))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code(q::suffix)))
  (quote q)
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.log_code[(A,q)]))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code suffix))) /\
 IterationRealized selected n u q D A e.
Proof.
 intros HA Hi;split;[now apply ResourceSubstitutionTransform.ResourceSubstitutionTransform.push_selected|].
 destruct(ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.walk_selected_realized
  k(S(k+n))i A q suffix Hi)as[Hw Hh].
 split;[exact Hw|];split;[exact Hh|];now apply standard_iteration_realization.
Qed.
End ResourceAnalysisLiftChainCoverage.
Print Assumptions ResourceAnalysisLiftChainCoverage.endpoint_application_typed.
Print Assumptions ResourceAnalysisLiftChainCoverage.generation_application_typed.
Print Assumptions ResourceAnalysisLiftChainCoverage.standard_iteration_realization.
Print Assumptions ResourceAnalysisLiftChainCoverage.selected_iteration_realization.
