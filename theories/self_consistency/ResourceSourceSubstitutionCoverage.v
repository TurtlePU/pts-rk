(** Standard scope of the ACTUAL computed substitution output. Reuse the
    existing all-term native scope witnesses, transporting their classifiers
    along the checked output fold and carrier bridge. This does not infer
    scope from generation, assume target scope, or invert arbitrary Church
    inhabitants. No second replacement/environment traversal is needed. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceCarrierBridge InternalScope InternalResources ScopeRealization
 ResourceRealization CodeSubstitution ResourceSourceSubstitutionRealization.
Module ResourceSourceSubstitutionCoverage.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.

Definition ScopeAt n(x:closed_term) :=
 ScopeRealization.ScopeRealization.ScopeTerm
  (InternalCarrier.InternalCarrier.quote (encode_nat n))
  (ResourceCarrierBridge.ResourceCarrierBridge.down_at x).
Lemma scope_at_sorted n x : Typed ε x carrier -> Typed ε(ScopeAt n x)(𝓤 12).
Proof.
 intro Hx;unfold ScopeAt,ScopeRealization.ScopeRealization.ScopeTerm,
  ResourceRealization.ResourceRealization.Rel;rewrite lift_closed_zero.
 eapply arrow_application.
 - eapply arrow_application;[exact InternalScope.InternalScope.scope_sorted|
     exact(InternalCarrier.InternalCarrier.quote_typed (encode_nat n))].
 - apply ResourceCarrierBridge.ResourceCarrierBridge.down_application;exact Hx.
Qed.
Lemma scope_at_equiv n x y : x=ᵝ y -> ScopeAt n x=ᵝ ScopeAt n y.
Proof.
 intro H;unfold ScopeAt,ScopeRealization.ScopeRealization.ScopeTerm,
  ResourceRealization.ResourceRealization.Rel,
  ResourceCarrierBridge.ResourceCarrierBridge.down_at.
 apply beta_app;[reflexivity|];apply beta_app;[reflexivity|exact H].
Qed.
Lemma scope_at_quote n c : ScopeAt n(quote c)=ᵝ
 ScopeRealization.ScopeRealization.ScopeTerm
  (InternalCarrier.InternalCarrier.quote (encode_nat n))(InternalCarrier.InternalCarrier.quote c).
Proof.
 unfold ScopeAt,ScopeRealization.ScopeRealization.ScopeTerm,
  ResourceRealization.ResourceRealization.Rel.
 apply beta_app;[reflexivity|apply ResourceCarrierBridge.ResourceCarrierBridge.down_quote_beta].
Qed.
Theorem scope_from_computation n(t:Term nat n)x :
 Typed ε x carrier -> x=ᵝ quote(encode_term t) ->
 Typed ε(ScopeRealization.ScopeRealization.scope_witness t)(ScopeAt n x).
Proof.
 intros Hx He;eapply tConv.
 - apply ScopeRealization.ScopeRealization.scope_witness_typed.
 - apply scope_at_sorted;exact Hx.
 - symmetry;eapply beta_trans;[apply scope_at_equiv;exact He|apply scope_at_quote].
Qed.
Theorem scope_quotation_typed n(t:Term nat n) :
 Typed ε(ScopeRealization.ScopeRealization.scope_witness t)(ScopeAt n(quote(encode_term t))).
Proof. apply scope_from_computation;[apply quote_typed|reflexivity]. Qed.

Definition computed_scope_witness k n(u:Term nat n)(M:Term nat(S(k+n))) :=
 ScopeRealization.ScopeRealization.scope_witness(@subst_at nat k n M u).
Theorem computed_scope_witness_typed k n(u:Term nat n)(M:Term nat(S(k+n))) :
 Typed ε(computed_scope_witness k n u M)
  (ScopeAt(k+n)(standard_projection k n u M)).
Proof.
 unfold computed_scope_witness;apply scope_from_computation;
 auto using standard_projection_typed,standard_projection_beta.
Qed.

(** Decoding supplies original source witnesses. Any successful original raw
    substitution has the same literal result as the native output fold. *)
Theorem raw_subst_projection c d e n(M:Term nat(S n))(u:Term nat n) :
 decode_term c(S n)=Some M -> decode_term d n=Some u ->
 CodeSubstitution.raw_subst c d=Some e ->
 standard_projection 0 n u M=ᵝ quote e.
Proof.
 intros HM Hu He.
 rewrite <-(term_decode_encode c(S n)M HM),<-(term_decode_encode d n u Hu)in He.
 rewrite CodeSubstitution.raw_subst_encode in He;injection He as <-.
 apply standard_projection_beta.
Qed.
End ResourceSourceSubstitutionCoverage.
Print Assumptions ResourceSourceSubstitutionCoverage.scope_from_computation.
Print Assumptions ResourceSourceSubstitutionCoverage.scope_quotation_typed.
Print Assumptions ResourceSourceSubstitutionCoverage.computed_scope_witness_typed.
Print Assumptions ResourceSourceSubstitutionCoverage.raw_subst_projection.
