(** Standard quotation coverage, including an independent source-scope
    witness and exhaustive external structural failure. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisConstructorRealization ResourceComparisonRealization.
Import ListNotations.
Module ResourceAnalysisRealization.
Import CommonCodes Core Structural.
Include ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.
Module CR := ResourceComparisonRealization.ResourceComparisonRealization.
Theorem standard_analysis_realization selected :
 (forall n M d G B e,A.Analysis selected n M d G B e ->
   AnalysisRealized selected n M d G B e) /\
 (forall n u As ds G e,A.ArgumentAnalysis selected n u As ds G e ->
   ArgumentsRealized selected n u As ds G e).
Proof.
 apply A.analysis_mutind.
 - intros n r.
   exists(Leaf(CR.result(encode_nat r)(encode_nat selected))),
    (constant_witness selected r(CR.zip(encode_nat r)(encode_nat selected))
      (CR.result(encode_nat r)(encode_nat selected))
      (CR.witness(encode_nat r)(encode_nat selected))).
   split;[apply leaf_typed,CR.result_typed|].
   split;[apply constant_witness_typed;auto using CR.zip_typed,CR.result_typed,CR.witness_typed|].
   apply leaf_evaluation,CR.result_beta.
 - intros;apply variable_realized.
 - intros n G ann body d B e H [p[h[Hp[Hh He]]]].
   exists p,(lambda_witness selected n(encode_term ann)(encode_term body)d G B p h).
   split;[exact Hp|];split;[now apply lambda_witness_typed|exact He].
 - intros n G D f u df ds As B e es H [p[h[Hp[Hh He]]]] K [q[k[Hq[Hk Hs]]]].
   exists(Both p q),(application_witness selected(encode_term f)(encode_term u)
     df ds G As B p D q(G++D)h k).
   split;[now apply both_typed|];split;[now apply application_witness_typed|now apply both_evaluation].
 - intros n u;exists(Leaf(GT.point true)),(nil_witness selected(encode_term u)).
   split;[apply leaf_typed,GT.point_typed|];split;[apply nil_witness_typed|apply leaf_evaluation;reflexivity].
 - intros n G D u A As d ds T e es H [p[h[Hp[Hh He]]]] K [q[k[Hq[Hk Hs]]]].
   exists(Both(Both p(Leaf(CR.result T A)))q),
    (cons_witness selected(encode_term u)A As d ds G T p D q(G++D)
      (CR.zip T A)(CR.result T A)h k(CR.witness T A)).
   split;[apply both_typed;[apply both_typed;[exact Hp|apply leaf_typed,CR.result_typed]|exact Hq]|].
   split;[apply cons_witness_typed;auto using CR.zip_typed,CR.result_typed,CR.witness_typed|].
   apply both_evaluation;[apply both_evaluation;[exact He|apply leaf_evaluation,CR.result_beta]|exact Hs].
Qed.

Theorem raw_analysis_realization selected n source proof G B e :
 A.RawAnalysis selected n source proof G B e ->
 exists p h scope,
  Typed ε p F.expression /\ Typed ε h(AnalysisAt selected source proof G B p) /\
  Typed ε scope(Scope.ScopeAt n source) /\
  app F.evaluate p =ᵝ GT.point(CC.eval e).
Proof.
 intros[M Hsrc HA];subst source.
 destruct(proj1(standard_analysis_realization selected) _ _ _ _ _ _ HA)
  as[p[h[Hp[Hh He]]]].
 exists p,h,(Scope.SR.scope_witness M);repeat split;auto using Scope.scope_quotation_typed.
Qed.

(** Structural failure is exhaustive externally. It is not a no-junk theorem
    for arbitrary inhabitants of the positive native graph. *)
Theorem all_raw_analysis_coverage selected n source proof :
 (A.analyse_raw selected n source proof=None /\
   forall G B e,~A.RawAnalysis selected n source proof G B e) \/
 exists G B e p h scope,
  A.analyse_raw selected n source proof=Some(G,B,e) /\
  Typed ε p F.expression /\ Typed ε h(AnalysisAt selected source proof G B p) /\
  Typed ε scope(Scope.ScopeAt n source) /\
  app F.evaluate p =ᵝ GT.point(ResourceTyping.ResourceTyping.valid selected n source proof).
Proof.
 destruct(A.analyse_raw selected n source proof)as[[[G B]e]|]eqn:E.
 - right;pose proof(A.raw_analysis_reconstruct _ _ _ _ _ _ _ E)as HA.
   destruct(raw_analysis_realization _ _ _ _ _ _ _ HA)as[p[h[s[Hp[Hh[Hs He]]]]]].
   exists G,B,e,p,h,s;repeat split;auto.
   rewrite(A.raw_analysis_validity _ _ _ _ _ _ _ HA);exact He.
 - left;split;[reflexivity|now apply A.raw_analysis_failure].
Qed.
Print Assumptions standard_analysis_realization.
Print Assumptions raw_analysis_realization.
Print Assumptions all_raw_analysis_coverage.
End ResourceAnalysisRealization.
