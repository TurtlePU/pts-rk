(** The source-scope coindex stays separate from the operational analysis.
    Its witness is the existing original annotated-syntax scope program,
    transported along the proved C1-to-C2 quotation computation. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceCarrierBridge ScopeRealization.
Module ResourceAnalysisScope.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module Bridge := ResourceCarrierBridge.ResourceCarrierBridge.
Module SR := ScopeRealization.ScopeRealization.
Definition ScopeAt n source := SR.ScopeTerm
 (Bridge.down_at(BC.quote(encode_nat n)))(Bridge.down_at(BC.quote source)).
Theorem scope_quotation_typed n(M:Term nat n) :
 Typed ε(SR.scope_witness M)(ScopeAt n(encode_term M)).
Proof.
 eapply tConv;[apply SR.scope_witness_typed| |].
 - unfold ScopeAt,SR.ScopeTerm,ResourceRealization.ResourceRealization.Rel;
   rewrite lift_closed_zero;eapply arrow_application;
   [eapply arrow_application;[exact InternalScope.InternalScope.scope_sorted|
     apply Bridge.down_application,BC.quote_typed]|apply Bridge.down_application,BC.quote_typed].
 - unfold ScopeAt,SR.ScopeTerm,ResourceRealization.ResourceRealization.Rel.
   apply beta_app;[apply beta_app;[reflexivity|symmetry;apply Bridge.down_quote_beta]|
    symmetry;apply Bridge.down_quote_beta].
Qed.
Theorem decoded_scope_typed n source(M:Term nat n) :
 decode_term source n=Some M -> Typed ε(SR.scope_witness M)(ScopeAt n source).
Proof.
 intro H;rewrite <-(term_decode_encode source n M H);apply scope_quotation_typed.
Qed.
Theorem scoped_raw_coverage n source :
 (exists M:Term nat n,decode_term source n=Some M) ->
 exists h,Typed ε h(ScopeAt n source).
Proof. intros[M H];exists(SR.scope_witness M);now apply decoded_scope_typed. Qed.
Print Assumptions scope_quotation_typed.
Print Assumptions decoded_scope_typed.
Print Assumptions scoped_raw_coverage.
End ResourceAnalysisScope.
