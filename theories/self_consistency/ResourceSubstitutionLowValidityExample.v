(** A rejected but structurally analysable root-beta example.  Its native
    source residual evaluates to false.  In the open context h:Bottom, the
    unchanged low Valid predicate is nevertheless inhabited.  This is not an
    accepted-input counterexample to external substitution preservation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisRealization
  ResourceSubstitutionComputedBeta ResourceExpressionValidity.
Import ListNotations.

Module ResourceSubstitutionLowValidityExample.
Import CommonCodes Core Structural ResourceTyping.ResourceTyping.

Definition classifier : code := arrow rnil ground.
Definition replacement : Term nat 0 := 𝓤 0.
Definition body : Term nat 1 := var fzero.
Definition source : Term nat 0 := app(lam(𝓤 0)body)replacement.
Definition proof : code := rapp(rabs(rvar classifier))(rcons rconst rnil).
Definition residual_expr := CheckerComparisons.CheckerComparisons.Both
 (ResourceTypingExpression.ResourceTypingExpression.type_expression classifier)
 (CheckerComparisons.CheckerComparisons.Both
   (CheckerComparisons.CheckerComparisons.Both
     (CheckerComparisons.CheckerComparisons.Compare(encode_nat 0)(encode_nat 0))
     (CheckerComparisons.CheckerComparisons.Compare ground classifier))
   (CheckerComparisons.CheckerComparisons.Truth true)).

Theorem source_analyse :
 ResourceTypingExpression.ResourceTypingExpression.analyse 0 source proof=
 Some([],classifier,residual_expr).
Proof. reflexivity. Qed.
Theorem source_analysis :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis 0 0 source proof
 [] classifier residual_expr.
Proof. apply ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_exact;exact source_analyse. Qed.
Theorem source_raw_analysis :
 ResourceTypingAnalysis.ResourceTypingAnalysis.RawAnalysis 0 0(encode_term source)proof
 [] classifier residual_expr.
Proof.
 apply ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis with(M:=source);
 [reflexivity|exact source_analysis].
Qed.
Theorem source_raw_analyse :
 ResourceTypingAnalysis.ResourceTypingAnalysis.analyse_raw 0 0(encode_term source)proof=
 Some([],classifier,residual_expr).
Proof. apply ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis_compute;exact source_raw_analysis. Qed.
Theorem residual_false : CheckerComparisons.CheckerComparisons.eval residual_expr=false.
Proof. reflexivity. Qed.
Theorem source_infer_rejected : infer 0 source proof=None.
Proof. reflexivity. Qed.
Theorem source_valid_false : valid 0 0(encode_term source)proof=false.
Proof.
 rewrite(ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis_validity
  0 0(encode_term source)proof [] classifier residual_expr source_raw_analysis).
 exact residual_false.
Qed.
Theorem classifier_well_formed : typeb classifier=true.
Proof. reflexivity. Qed.
Theorem classifier_mismatch : ground<>classifier.
Proof. discriminate. Qed.
Theorem target_infer_ground : infer 0 replacement rconst=Some([],ground).
Proof. reflexivity. Qed.
Theorem original_substitution : subst body replacement=replacement.
Proof. reflexivity. Qed.
Theorem worker_computes :
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk 0 body(rvar classifier)[rconst]=
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done rconst[(classifier,rconst)][].
Proof. reflexivity. Qed.
Theorem beta_computes :
 ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta.contract_beta body proof=
 ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta.Rewritten rconst[(classifier,rconst)].
Proof. reflexivity. Qed.
Theorem no_external_target_analysis G e :
 ~ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis 0 0 replacement rconst G classifier e.
Proof.
 intro H;apply ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_exact in H.
 discriminate H.
Qed.

(** This existential is constructed by the already proved standard raw
    realization, without turning rejected data into infer-success. *)
Theorem source_native_realized : exists p h scope,
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisRealization.ResourceAnalysisRealization.AnalysisAt
  0(encode_term source)proof [] classifier p) /\
 Typed ε scope(ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt 0(encode_term source)) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
  GuardedTables.GuardedTables.point false.
Proof.
 destruct(ResourceAnalysisRealization.ResourceAnalysisRealization.raw_analysis_realization
  0 0(encode_term source)proof [] classifier residual_expr source_raw_analysis)
 as[p[h[scope[Hp[Hh[Hs He]]]]]].
 exists p,h,scope;repeat split;auto;rewrite residual_false in He;exact He.
Qed.

Definition ValidAt(p:closed_term) := app ResourceExpressionValidity.ResourceExpressionValidity.validity p.
Lemma validity_unfold_schema :
 app(lift_closed ResourceExpressionValidity.ResourceExpressionValidity.validity)(@var nat 1 fzero)=ᵝ
 InternalExecutionGraph.InternalExecutionGraph.holds_at
  (app(lift_closed InternalComparisonFolds.InternalComparisonFolds.evaluate)(var fzero)).
Proof. apply(RkCheck.check_conv_sound 128);vm_compute;reflexivity. Qed.
Lemma validity_unfold p : ValidAt p =ᵝ
 InternalExecutionGraph.InternalExecutionGraph.holds_at
  (app InternalComparisonFolds.InternalComparisonFolds.evaluate p).
Proof.
 pose proof(replace_equiv(fin_match p(fun i:Fin 0=>match i with end))
  _ _ validity_unfold_schema)as H.
 unfold ValidAt,InternalExecutionGraph.InternalExecutionGraph.holds_at in *.
 structural_substitution_in H;exact H.
Qed.
Theorem false_residual_valid_beta p :
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
 GuardedTables.GuardedTables.point false -> ValidAt p =ᵝ Bottom.
Proof.
 intro Hp;etransitivity;[apply validity_unfold|].
 etransitivity;[|apply InternalExecutionGraph.InternalExecutionGraph.holds_point_false_beta].
 unfold InternalExecutionGraph.InternalExecutionGraph.holds_at.
 repeat apply beta_app;try reflexivity;exact Hp.
Qed.
Theorem false_residual_valid_in_bottom p :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
  GuardedTables.GuardedTables.point false ->
 Typed(ε & Bottom)(var fzero)(lift_closed(ValidAt p)).
Proof.
 intros Hp He.
 eapply(tConv(r:=1)).
 - exact(tV(ε & Bottom)fzero).
 - change(Typed(ε & Bottom)(lift_closed(ValidAt p))(lift_closed(𝓤 1))).
   apply lift_closed_typed.
   unfold ValidAt;eapply arrow_application;
   [exact ResourceExpressionValidity.ResourceExpressionValidity.validity_sorted|exact Hp].
 - change(@lift_closed 1 Bottom =ᵝ lift_closed(ValidAt p)).
   symmetry;apply rename_equiv,false_residual_valid_beta;exact He.
Qed.

End ResourceSubstitutionLowValidityExample.
Print Assumptions ResourceSubstitutionLowValidityExample.source_raw_analysis.
Print Assumptions ResourceSubstitutionLowValidityExample.beta_computes.
Print Assumptions ResourceSubstitutionLowValidityExample.no_external_target_analysis.
Print Assumptions ResourceSubstitutionLowValidityExample.source_native_realized.
Print Assumptions ResourceSubstitutionLowValidityExample.false_residual_valid_in_bottom.
