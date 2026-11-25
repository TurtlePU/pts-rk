(** Original annotated three-occurrence beta test for the next driver.
    Three resource occurrences and the inner lambda annotation are distinct
    substitution sites. This file does not construct a native driver. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
  ResourceOccurrenceSource ResourceAnalysisShift ResourceTypingAnalysis ResourceTyping.

Module ResourceAnalysisBinderBeta.
Definition body {n}(k:Term nat n) : Term nat(S n) :=
  app(app(app(shift k)(var fzero))
    (lam(var fzero)(var(fsucc fzero))))(var fzero).
Definition redex {n}(annotation k u:Term nat n) : Term nat n :=
  app(lam annotation(body k))u.
Definition contractum {n}(k u:Term nat n) : Term nat n :=
  app(app(app k u)(lam u(shift u)))u.

Theorem substitution_exact {n}(k u:Term nat n) :
  subst(body k)u=contractum k u.
Proof.
  unfold body,contractum,subst;cbn[replace fin_match transpose].
  change(app(app(app(subst(shift k)u)u)(lam u(shift u)))u=
    app(app(app k u)(lam u(shift u)))u).
  now rewrite ResourceOccurrenceSource.ResourceOccurrenceSource.subst_shift_exact.
Qed.
Theorem original_beta {n}(annotation k u:Term nat n) :
  redex annotation k u →ᵝ contractum k u.
Proof. unfold redex;rewrite <-substitution_exact;apply step_beta. Qed.
Theorem raw_substitution_exact {n}(k u:Term nat n) :
  raw_subst(encode_term(body k))(encode_term u)=Some(encode_term(contractum k u)).
Proof. rewrite raw_subst_encode,substitution_exact;reflexivity. Qed.

(** Both annotation and body are checked in their correct scopes. The
    computational occurrence below y becomes var1, not the new bound var0. *)
Theorem free_variable_not_captured (k:Term nat 1) :
  subst(body k)(var fzero)=
  app(app(app k(var fzero))(lam(var fzero)(var(fsucc fzero))))(var fzero).
Proof. rewrite substitution_exact;reflexivity. Qed.
Theorem captured_candidate_distinct (k:Term nat 1) :
  contractum k(var fzero)<>
  app(app(app k(var fzero))(lam(var fzero)(var fzero)))(var fzero).
Proof. discriminate. Qed.

(** The universal external shift theorem constructs the middle lambda's
    actual analysis, with unchanged ordered context and residual. *)
Theorem shifted_argument_lambda selected n(u:Term nat n)d G T e :
  ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n u d G T e ->
  ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis selected n(lam u(shift u))
    (ResourceTyping.ResourceTyping.rabs d)G
    (ResourceTyping.ResourceTyping.arrow ResourceTyping.ResourceTyping.rnil T)e.
Proof.
  intro H;apply(proj2(ResourceAnalysisShift.ResourceAnalysisShift.analysis_shift_zero
    selected n u d G T e))in H.
  pose proof(ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_lambda
    selected n(ResourceTyping.ResourceTyping.shifted G)u(shift u)d T e H)as L.
  rewrite <-ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero in L.
  rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_outer,
    ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_bound in L.
  exact L.
Qed.
End ResourceAnalysisBinderBeta.
Print Assumptions ResourceAnalysisBinderBeta.original_beta.
Print Assumptions ResourceAnalysisBinderBeta.raw_substitution_exact.
Print Assumptions ResourceAnalysisBinderBeta.shifted_argument_lambda.
