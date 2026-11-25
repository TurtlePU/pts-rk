(** Standard quoted coverage of the independent native lifting driver.
    One chosen residual program is shared at both endpoints. No arbitrary
    native graph inversion, proof-history equality or output-graph premise
    occurs in this construction. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisLiftConstructorRealization ResourceComparisonRealization.
Import ListNotations.
Module ResourceAnalysisLiftRealization.
Import CommonCodes Core Structural.
Definition AnalysisRealized selected n(M:Term nat n)d G B e k :=
 exists p h,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt selected k(encode_term M)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k M)d G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)B p) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e).
Definition ArgumentsRealized selected n(u:Term nat n)As ds G e k :=
 exists p h,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.ArgumentsAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)As ds G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)p) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e).
Theorem standard_analysis_realization selected :
 (forall n M d G B e,ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n M d G B e ->
   forall k,AnalysisRealized selected n M d G B e k) /\
 (forall n u As ds G e,ResourceTypingAnalysis.ResourceTypingAnalysis.ArgumentAnalysis selected n u As ds G e ->
   forall k,ArgumentsRealized selected n u As ds G e k).
Proof.
 apply ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_mutind.
 - intros n r k.
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonRealization.ResourceComparisonRealization.result(encode_nat r)(encode_nat selected))),
    (ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.constant_witness selected k r(ResourceComparisonRealization.ResourceComparisonRealization.zip(encode_nat r)(encode_nat selected))
      (ResourceComparisonRealization.ResourceComparisonRealization.result(encode_nat r)(encode_nat selected))(ResourceComparisonRealization.ResourceComparisonRealization.witness(encode_nat r)(encode_nat selected))).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,ResourceComparisonRealization.ResourceComparisonRealization.result_typed|].
   split;[apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.constant_witness_typed;auto using ResourceComparisonRealization.ResourceComparisonRealization.zip_typed,ResourceComparisonRealization.ResourceComparisonRealization.result_typed,ResourceComparisonRealization.ResourceComparisonRealization.witness_typed|].
   apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceComparisonRealization.ResourceComparisonRealization.result_beta.
 - intros n i A k.
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(app(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker true)(BranchingCarrier.BranchingCarrier.quote A))),(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.variable_witness selected k(fin_number i)A).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed;eapply arrow_application;[apply ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_typed|apply BranchingCarrier.BranchingCarrier.quote_typed]|].
   split;[apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.variable_witness_typed|].
   rewrite(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact A));apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_quote_beta.
 - intros n G ann body d B e H IH k.
   destruct(IH(S k))as[p[h[Hp[Hh He]]]].
   exists p,(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.lambda_witness selected k n ann body d G B p h).
   split;[exact Hp|];split;[now apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.lambda_witness_typed|exact He].
 - intros n G D f u df ds As B e es H IH K IK k.
   destruct(IH k)as[p[h[Hp[Hh He]]]];destruct(IK k)as[q[j[Hq[Hj Hs]]]].
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p q),(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.application_witness selected k n f u df ds G As B p D q h j).
   split;[now apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed|];split;[now apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.application_witness_typed|now apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation].
 - intros n u k;exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true)),(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.nil_witness selected k n u).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,GuardedTables.GuardedTables.point_typed|];split;[apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.nil_witness_typed|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation;reflexivity].
 - intros n G D u A As d ds T e es H IH K IK k.
   destruct(IH k)as[p[h[Hp[Hh He]]]];destruct(IK k)as[q[j[Hq[Hj Hs]]]].
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(ResourceComparisonRealization.ResourceComparisonRealization.result T A)))q),
    (ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.cons_witness selected k n u A As d ds G T p D q
      (ResourceComparisonRealization.ResourceComparisonRealization.zip T A)(ResourceComparisonRealization.ResourceComparisonRealization.result T A)h j(ResourceComparisonRealization.ResourceComparisonRealization.witness T A)).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed;[exact Hp|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,ResourceComparisonRealization.ResourceComparisonRealization.result_typed]|exact Hq]|].
   split;[apply ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.cons_witness_typed;auto using ResourceComparisonRealization.ResourceComparisonRealization.zip_typed,ResourceComparisonRealization.ResourceComparisonRealization.result_typed,ResourceComparisonRealization.ResourceComparisonRealization.witness_typed|].
   apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation;[exact He|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,ResourceComparisonRealization.ResourceComparisonRealization.result_beta]|exact Hs].
Qed.
Theorem original_analysis_realization selected k n(M:Term nat(k+n))d G B e :
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected(k+n)M d G B e ->
 exists p h,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt selected k(encode_term M)(encode_term(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n M))d G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)B p) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e).
Proof.
 intro H;destruct(proj1(standard_analysis_realization selected) _ _ _ _ _ _ H k)as[p[h[Hp[Hh He]]]].
 exists p,h;rewrite <-ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code_exact;auto.
Qed.
Theorem original_arguments_realization selected k n(u:Term nat(k+n))As ds G e :
 ResourceTypingAnalysis.ResourceTypingAnalysis.ArgumentAnalysis selected(k+n)u As ds G e ->
 exists p h,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.ArgumentsAt selected k(encode_term u)(encode_term(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n u))As ds G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)p) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e).
Proof.
 intro H;destruct(proj2(standard_analysis_realization selected) _ _ _ _ _ _ H k)as[p[h[Hp[Hh He]]]].
 exists p,h;rewrite <-ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code_exact;auto.
Qed.
Theorem raw_analysis_realization selected k n source target proof G B e :
 ResourceTypingAnalysis.ResourceTypingAnalysis.RawAnalysis selected n source proof G B e ->
 CodeSubstitution.raw_rename(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k)source=Some target ->
 exists p h,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt selected k source target proof G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)B p) /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e).
Proof.
 intros[M Hsrc HA]Hr;subst source.
 rewrite(ResourceSourceLiftRealization.ResourceSourceLiftRealization.raw_shifted_code M k)in Hr;injection Hr as <-.
 exact(proj1(standard_analysis_realization selected) _ _ _ _ _ _ HA k).
Qed.
(** Exhaustive external failure coverage does not assert native no-junk. *)
Theorem all_raw_analysis_coverage selected k n source target proof :
 CodeSubstitution.raw_rename(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k)source=Some target ->
 (ResourceTypingAnalysis.ResourceTypingAnalysis.analyse_raw selected n source proof=None /\
   forall G B e,~ResourceTypingAnalysis.ResourceTypingAnalysis.RawAnalysis selected n source proof G B e) \/
 exists G B e p h,
  ResourceTypingAnalysis.ResourceTypingAnalysis.analyse_raw selected n source proof=Some(G,B,e) /\
  Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
  Typed ε h(ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.AnalysisAt selected k source target proof G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)B p) /\
  app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ GuardedTables.GuardedTables.point(ResourceTyping.ResourceTyping.valid selected n source proof).
Proof.
 intro Hr;destruct(ResourceTypingAnalysis.ResourceTypingAnalysis.analyse_raw selected n source proof)as[[[G B]e]|]eqn:E.
 - right;pose proof(ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis_reconstruct _ _ _ _ _ _ _ E)as HA.
   destruct(raw_analysis_realization _ _ _ _ _ _ _ _ _ HA Hr)as[p[h[Hp[Hh He]]]].
   exists G,B,e,p,h;repeat split;auto.
   rewrite(ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis_validity _ _ _ _ _ _ _ HA);exact He.
 - left;split;[reflexivity|now apply ResourceTypingAnalysis.ResourceTypingAnalysis.raw_analysis_failure].
Qed.
End ResourceAnalysisLiftRealization.
Print Assumptions ResourceAnalysisLiftRealization.standard_analysis_realization.
Print Assumptions ResourceAnalysisLiftRealization.original_analysis_realization.
Print Assumptions ResourceAnalysisLiftRealization.original_arguments_realization.
Print Assumptions ResourceAnalysisLiftRealization.raw_analysis_realization.
Print Assumptions ResourceAnalysisLiftRealization.all_raw_analysis_coverage.
