(** Raw operational coverage, independent of resource acceptance.  A positive
    source analysis fixes the proof shape and number/order of selected sites.
    An equally long replacement prefix therefore executes literally, even if
    its certificates have wrong resource classifiers or false residuals.
    This does not construct a target Analysis or a native worker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTypingAnalysis
  ResourceSubstitutionTransform ResourceSubstitutionComputedBeta
  ResourceSubstitutionFailure.
Import ListNotations.

Module ResourceSubstitutionFailureCoverage.
Import ResourceTyping.ResourceTyping ResourceTypingAnalysis.ResourceTypingAnalysis
  ResourceSubstitutionSplice.ResourceSubstitutionSplice
  ResourceSubstitutionTransform.ResourceSubstitutionTransform
  ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta.

Lemma split_exact_length {A:Type} (xs:list A) m n : length xs=m+n ->
  exists left right, xs=left++right /\ length left=m /\ length right=n.
Proof.
  revert xs;induction m as[|m IH];intros xs H.
  - exists [],xs;cbn;auto.
  - destruct xs as[|x xs];[cbn in H;lia|].
    cbn in H;destruct(IH xs ltac:(lia))as[left[right[-> [HL HR]]]].
    exists(x::left),right;cbn;auto.
Qed.

Lemma analysis_arguments_walk_total selected :
 (forall n M d G A e, Analysis selected n M d G A e ->
  forall k qs suffix, length qs=length(selected_types k G) ->
  exists out,walk k M d(qs++suffix)=
    Done out(combine(selected_types k G)qs)suffix) /\
 (forall n u As ds G e, ArgumentAnalysis selected n u As ds G e ->
  forall k qs suffix, length qs=length(selected_types k G) ->
  exists out,walk_list(walk k u)ds(qs++suffix)=
    Done out(combine(selected_types k G)qs)suffix).
Proof.
  apply analysis_mutind.
  - intros n r k qs suffix Hlen.
    destruct qs;[exists rconst;reflexivity|cbn in Hlen;lia].
  - intros n i A k qs suffix Hlen.
    cbn[selected_types]in Hlen.
    destruct(fin_number i=?k)eqn:Hi.
    + destruct qs as[|q qs];[cbn in Hlen;lia|].
      destruct qs;[|cbn in Hlen;lia].
      exists q;cbn[walk rvar selected_types];now rewrite Hi.
    + destruct qs;[|cbn in Hlen;lia].
      exists(rvar A);cbn[walk rvar selected_types];now rewrite Hi.
  - intros n G ann body d B e HA IH k qs suffix Hlen.
    rewrite <-selected_types_outer in Hlen.
    destruct(IH(S k)qs suffix Hlen)as[out Hout].
    exists(rabs out);cbn[walk rabs];rewrite Hout.
    cbn[map_output];now rewrite selected_types_outer.
  - intros n G D f u df ds As B e es HA IHf HB IHu k qs suffix Hlen.
    rewrite selected_types_app,app_length in Hlen.
    destruct(split_exact_length qs _ _ Hlen)as[xs[ys[-> [Hx Hy]]]].
    destruct(IHf k xs(ys++suffix)Hx)as[df' Hf].
    destruct(IHu k ys suffix Hy)as[ds' Hd].
    exists(rapp df' ds');rewrite <-app_assoc.
    cbn[walk rapp];rewrite Hf,Hd,selected_types_app.
    rewrite combine_app_exact by lia;reflexivity.
  - intros n u k qs suffix Hlen.
    destruct qs;[exists rnil;reflexivity|cbn in Hlen;lia].
  - intros n G D u A As d ds T e es HA IHu HB IHds k qs suffix Hlen.
    rewrite selected_types_app,app_length in Hlen.
    destruct(split_exact_length qs _ _ Hlen)as[xs[ys[-> [Hx Hy]]]].
    destruct(IHu k xs(ys++suffix)Hx)as[d' Hd].
    destruct(IHds k ys suffix Hy)as[ds' Hds].
    exists(rcons d' ds');rewrite <-app_assoc.
    cbn[walk_list rcons];rewrite Hd,Hds,selected_types_app.
    rewrite combine_app_exact by lia;reflexivity.
Qed.

Theorem analysis_walk_total selected n(M:Term nat n)d G A e k qs suffix :
 Analysis selected n M d G A e ->
 length qs=length(selected_types k G) ->
 exists out,walk k M d(qs++suffix)=
   Done out(combine(selected_types k G)qs)suffix.
Proof.
 intros HA HL;exact(proj1(analysis_arguments_walk_total selected)
   n M d G A e HA k qs suffix HL).
Qed.

Theorem arguments_walk_total selected n(u:Term nat n)As ds G e k qs suffix :
 ArgumentAnalysis selected n u As ds G e ->
 length qs=length(selected_types k G) ->
 exists out,walk_list(walk k u)ds(qs++suffix)=
   Done out(combine(selected_types k G)qs)suffix.
Proof.
 intros HA HL;exact(proj2(analysis_arguments_walk_total selected)
   n u As ds G e HA k qs suffix HL).
Qed.

Lemma read_stream_fold xs : read_stream(fold_right rcons rnil xs)=Some xs.
Proof. induction xs;[reflexivity|cbn[fold_right rcons read_stream];now rewrite IHxs]. Qed.

Lemma analysis_argument_stream selected n(u:Term nat n)As ds G e :
 ArgumentAnalysis selected n u As ds G e ->
 exists labels qs,read_stream As=Some labels /\ read_stream ds=Some qs /\
   length qs=length labels.
Proof.
 intro H;induction H.
 - exists [],[];repeat split;reflexivity.
 - destruct IHArgumentAnalysis as[labels[qs[HL[HQ Hlen]]]].
   exists(A::labels),(d::qs);cbn[rcons read_stream];rewrite HL,HQ.
   repeat split;try reflexivity;cbn[length];now rewrite Hlen.
Qed.

Theorem raw_contract_from_analyses selected n(body:Term nat(S n))(u:Term nat n)
 db G B eb ds D es :
 Analysis selected(S n)body db G B eb ->
 ArgumentAnalysis selected n u(bound G)ds D es ->
 exists qs out,
 read_stream ds=Some qs /\
 walk 0 body db qs=Done out(combine(selected_types 0 G)qs)[] /\
 contract_beta body(rapp(rabs db)ds)=
   Rewritten out(combine(selected_types 0 G)qs).
Proof.
 intros HB HA.
 destruct(analysis_argument_stream _ _ _ _ _ _ _ HA)
   as[labels[qs[HL[HQ Hlen]]]].
 rewrite bound_selected,read_stream_fold in HL;inversion HL;subst labels.
 destruct(analysis_walk_total _ _ _ _ _ _ _ 0 qs [] HB Hlen)as[out HW].
 rewrite app_nil_r in HW;exists qs,out;repeat split;auto.
 eapply contract_beta_from_walk; eassumption.
Qed.

Theorem raw_contract_total selected n(ann:Term nat n)body u input G A e :
 Analysis selected n(app(lam ann body)u)input G A e ->
 exists out used,contract_beta body input=Rewritten out used.
Proof.
 intro H;apply analysis_exact in H.
 destruct input as[t|h fields];[discriminate|].
 destruct h as[t|h junk1];[destruct t;try discriminate|discriminate].
 destruct fields as[t|df ds];[discriminate|].
 destruct df as[t|h db];[discriminate|].
 destruct h as[t|h junk2];[destruct t;try discriminate|discriminate].
 cbn[ResourceTypingExpression.ResourceTypingExpression.analyse]in H.
 destruct(ResourceTypingExpression.ResourceTypingExpression.analyse selected body db)
   as[[[D B]eb]|]eqn:HB;[|discriminate].
 cbn[arrow]in H.
 destruct(ResourceTypingExpression.ResourceTypingExpression.analyse_args
   (ResourceTypingExpression.ResourceTypingExpression.analyse selected u)(bound D)ds)
   as[[F es]|]eqn:HA;[|discriminate].
 apply analysis_exact in HB;apply arguments_exact in HA.
 destruct(raw_contract_from_analyses selected n body u db D B eb ds F es HB HA)
   as[qs[out[HQ[HW HC]]]].
 eauto.
Qed.

(** Failure cannot be confused with rejection of a completed target.  The
    conclusions below concern the actual input and compatible supplied stream;
    they do not assert that a rejected source stays rejected after success. *)
Theorem walk_failure_excludes_inputs selected k n(M:Term nat(S(k+n)))(u:Term nat n)
 d G A qs Ds suffix why :
 walk k M d(qs++suffix)=Failed why ->
 infer selected M d=Some(G,A) ->
 ~ Inputs selected u(selected_types k G)qs Ds.
Proof.
 intros HF HI HInputs.
 destruct(walk_subst_at selected k n M u d G A qs Ds HI HInputs suffix)
   as[out[H[HW _]]];congruence.
Qed.

Theorem close_walk_failure_excludes_inputs selected k n(M:Term nat(S(k+n)))(u:Term nat n)
 d G A qs Ds why :
 close_walk k M d qs=Failed why -> infer selected M d=Some(G,A) ->
 ~ Inputs selected u(selected_types k G)qs Ds.
Proof.
 intros HF HI HInputs.
 destruct(walk_subst_at selected k n M u d G A qs Ds HI HInputs [])
   as[out[H[HW _]]];rewrite app_nil_r in HW.
 unfold close_walk in HF;rewrite HW in HF;discriminate.
Qed.

Theorem raw_contract_failure_excludes_analysis selected n(ann:Term nat n)body u input :
 (forall out used,contract_beta body input<>Rewritten out used) ->
 forall G A e,~Analysis selected n(app(lam ann body)u)input G A e.
Proof.
 intros HF G A e HA;destruct(raw_contract_total _ _ _ _ _ _ _ _ _ HA)
   as[out[used HE]];exact(HF out used HE).
Qed.

Theorem contract_failure_rejects selected n(ann:Term nat n)body u input :
 (forall out used,contract_beta body input<>Rewritten out used) ->
 infer selected(app(lam ann body)u)input=None.
Proof.
 intro HF;destruct(infer selected(app(lam ann body)u)input)as[[G A]|]eqn:HI;
   [|reflexivity].
 destruct(accepted_contract_beta selected n ann body u input G A HI)
   as[out[used[H[HE _]]]];exfalso;exact(HF out used HE).
Qed.

(** The worker really succeeds in the existing structural-failure example.
    Thus the Failed constructor and a Done output with no target analysis
    require distinct cases in any future failure-capable native invariant. *)
Theorem done_can_have_no_target_analysis selected :
 contract_beta ResourceSubstitutionOrder.ResourceSubstitutionOrder.body
   ResourceSubstitutionFailure.ResourceSubstitutionFailure.input=
 Rewritten ResourceSubstitutionFailure.ResourceSubstitutionFailure.output
   [(ResourceSubstitutionOrder.ResourceSubstitutionOrder.function_type ground ground,rvar ground)] /\
 ResourceTypingExpression.ResourceTypingExpression.analyse selected
   ResourceSubstitutionOrder.ResourceSubstitutionOrder.target
   ResourceSubstitutionFailure.ResourceSubstitutionFailure.output=None.
Proof. split;reflexivity. Qed.

End ResourceSubstitutionFailureCoverage.
Print Assumptions ResourceSubstitutionFailureCoverage.analysis_walk_total.
Print Assumptions ResourceSubstitutionFailureCoverage.arguments_walk_total.
Print Assumptions ResourceSubstitutionFailureCoverage.raw_contract_total.
Print Assumptions ResourceSubstitutionFailureCoverage.contract_failure_rejects.
Print Assumptions ResourceSubstitutionFailureCoverage.done_can_have_no_target_analysis.
