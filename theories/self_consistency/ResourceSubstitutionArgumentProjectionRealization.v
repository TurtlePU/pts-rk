(** Actual nil/cons projection computation and arbitrary finite-list readback.
    The result is obtained by folding the driver, not by returning its output
    index. Replacement certificates are opaque throughout both beta proofs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSubstitutionArguments ResourceSubstitutionArgumentProjection
  ResourceSubstitutionArgumentsRealization ResourceSubstitutionListsRealization
  ResourceSubstitutionNativeSelectedRealization ResourceSubstitutionNativeSelectedConsumers
  ResourceSourceLiftBinaryRealization NamedBeta.
Import ListNotations.
Module ResourceSubstitutionArgumentProjectionRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.

Definition project {n} output(k m ds stream outs used rest h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed
   (ResourceSubstitutionArgumentProjection.ResourceSubstitutionArgumentProjection.extract output))
 [k;m;ds;stream;outs;used;rest;h].
Definition child_project {n}(k m d stream out used rest h:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed
  (ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.extract
    ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field))
 [k;m;d;stream;out;used;rest;h].
Definition nil_native {n}(k m stream gk gm gs:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed ResourceSubstitutionArguments.ResourceSubstitutionArguments.nil)
 [k;m;stream;gk;gm;gs].
Definition cons_native {n}(k m q ds stream out used mid outs tailused rest log hc ht hl:Term nat n) :=
 NamedBeta.NamedBeta.apply_spine(lift_closed ResourceSubstitutionArguments.ResourceSubstitutionArguments.cons)
 [k;m;q;ds;stream;out;used;mid;outs;tailused;rest;log;hc;ht;hl].
Definition z0 : Term nat 6 := var fzero.
Definition z1 : Term nat 6 := var (fsucc fzero).
Definition z2 : Term nat 6 := var (fsucc (fsucc fzero)).
Definition z3 : Term nat 6 := var (fsucc (fsucc (fsucc fzero))).
Definition z4 : Term nat 6 := var (fsucc (fsucc (fsucc (fsucc fzero)))).
Definition z5 : Term nat 6 := var (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Definition v0 : Term nat 15 := var fzero.
Definition v1 : Term nat 15 := var (fsucc fzero).
Definition v2 : Term nat 15 := var (fsucc (fsucc fzero)).
Definition v3 : Term nat 15 := var (fsucc (fsucc (fsucc fzero))).
Definition v4 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc fzero)))).
Definition v5 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Definition v6 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Definition v7 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))).
Definition v8 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))).
Definition v9 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))).
Definition v10 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))))).
Definition v11 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))))).
Definition v12 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))))))).
Definition v13 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))))))).
Definition v14 : Term nat 15 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))))))))).

Lemma nil_schema output :
 project output z0 z1 NilTerm z2 NilTerm NilTerm z2(nil_native z0 z1 z2 z3 z4 z5)
 =ᵝ if output then NilTerm else z2.
Proof. destruct output;apply(RkEval.convert_equal_sound 4096);vm_compute;reflexivity. Qed.
Theorem nil_constructor_beta {n} output(k m stream gk gm gs:Term nat n) :
 project output k m NilTerm stream NilTerm NilTerm stream(nil_native k m stream gk gm gs)
 =ᵝ if output then NilTerm else stream.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match m(fin_match stream(fin_match gk
   (fin_match gm(fin_match gs(fun i:Fin 0=>match i with end)))))))
   _ _(nil_schema output))as H.
 destruct output;unfold project,nil_native,NilTerm,z0,z1,z2,z3,z4,z5 in *;
 cbn[NamedBeta.NamedBeta.apply_spine]in *;structural_substitution_in H;exact H.
Qed.
Lemma cons_schema output :
 project output v0 v1(ConsTerm v2 v3)v4(ConsTerm v5 v8)v11 v10
   (cons_native v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14)
 =ᵝ if output then
   ConsTerm(child_project v0 v1 v2 v4 v5 v6 v7 v12)
    (project output v0 v1 v3 v7 v8 v9 v10 v13)
   else project output v0 v1 v3 v7 v8 v9 v10 v13.
Proof. destruct output;apply(RkEval.convert_equal_sound 4096);vm_compute;reflexivity. Qed.
Theorem cons_constructor_beta {n} output
 (k m q ds stream out used mid outs tailused rest log hc ht hl:Term nat n) :
 project output k m(ConsTerm q ds)stream(ConsTerm out outs)log rest
   (cons_native k m q ds stream out used mid outs tailused rest log hc ht hl)
 =ᵝ if output then
   ConsTerm(child_project k m q stream out used mid hc)
    (project output k m ds mid outs tailused rest ht)
   else project output k m ds mid outs tailused rest ht.
Proof.
 pose proof(replace_equiv (fin_match k (fin_match m (fin_match q (fin_match ds (fin_match stream (fin_match out (fin_match used (fin_match mid (fin_match outs (fin_match tailused (fin_match rest (fin_match log (fin_match hc (fin_match ht (fin_match hl (fun i:Fin 0=>match i with end))))))))))))))))
   _ _(cons_schema output))as H.
 destruct output;unfold project,child_project,cons_native,ConsTerm,PairTerm,
  v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14 in *;
 cbn[NamedBeta.NamedBeta.apply_spine]in *;structural_substitution_in H;exact H.
Qed.
Lemma cons_congruence {n}(x y xs ys:Term nat n) :
 x =ᵝ y -> xs =ᵝ ys -> ConsTerm x xs =ᵝ ConsTerm y ys.
Proof.
 intros Hx Hxs;unfold ConsTerm,PairTerm;apply beta_app;
 [apply beta_refl|apply beta_app;[apply beta_app;[apply beta_refl|exact Hx]|exact Hxs]].
Qed.

Import ResourceSubstitutionArgumentsRealization.ResourceSubstitutionArgumentsRealization
 ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.
Theorem project_application output k m ds stream outs used rest h :
 Typed ε k carrier -> Typed ε m carrier -> Typed ε ds carrier -> Typed ε stream carrier ->
 Typed ε outs carrier -> Typed ε used carrier -> Typed ε rest carrier ->
 Typed ε h(ResourceSubstitutionArgumentsRealization.ResourceSubstitutionArgumentsRealization.At
  k m ds stream outs used rest) ->
 Typed ε(project output k m ds stream outs used rest h)carrier.
Proof.
 intros Hk Hm Hd Hs Ho Hu Hr Hh;unfold project;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceSubstitutionArgumentProjection.ResourceSubstitutionArgumentProjection.endpoints)
  (e:=fun _=>None)
  (F:=ResourceSubstitutionArgumentProjection.ResourceSubstitutionArgumentProjection.extract_type)
  (body:=ResourceSubstitutionArguments.ResourceSubstitutionArguments.C).
 - unfold ResourceSubstitutionArgumentProjection.ResourceSubstitutionArgumentProjection.endpoints,
     ResourceSubstitutionArguments.ResourceSubstitutionArguments.indices;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [reflexivity|first[exact Hk|exact Hm|exact Hd|exact Hs|exact Ho|exact Hu|exact Hr|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact(ResourceSubstitutionArgumentProjection.ResourceSubstitutionArgumentProjection.extract_typed output).
Qed.
Definition standard_projection output k slots suffix :=
 project output(quote(encode_nat k))(quote(source_code k))(quote(list_code(input_codes slots)))
  (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
  (quote(log_code slots))(quote(list_code suffix))(argument_witness k slots suffix).
Theorem standard_projection_typed output k slots suffix :
 Typed ε(standard_projection output k slots suffix)carrier.
Proof.
 unfold standard_projection;apply project_application;
 auto using quote_typed,argument_witness_typed.
Qed.
Theorem argument_projection_beta output k slots suffix :
 standard_projection output k slots suffix =ᵝ
 quote(list_code(if output then output_codes slots else suffix)).
Proof.
 revert output;induction slots as[|[A q]slots IH];intro output;destruct output.
 - pose proof(@nil_constructor_beta 0 true
      (quote(encode_nat k))(quote(source_code k))(quote(list_code suffix))
      (generation4(encode_nat k))(generation4(source_code k))
      (generation4(list_code suffix)))as H.
   unfold nil_native,NilTerm in H;rewrite !lift_closed_zero in H;exact H.
 - pose proof(@nil_constructor_beta 0 false
      (quote(encode_nat k))(quote(source_code k))(quote(list_code suffix))
      (generation4(encode_nat k))(generation4(source_code k))
      (generation4(list_code suffix)))as H.
   unfold nil_native,NilTerm in H;rewrite !lift_closed_zero in H;exact H.
 - pose proof(@cons_constructor_beta 0 true
     (quote(encode_nat k))(quote(source_code k))
     (quote(ResourceTyping.ResourceTyping.rvar A))(quote(list_code(input_codes slots)))
     (quote(list_code(q::output_codes slots++suffix)))(quote q)(quote(log_code[(A,q)]))
     (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
     (quote(log_code slots))(quote(list_code suffix))(quote(log_code((A,q)::slots)))
     (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.witness
       k A q(output_codes slots++suffix))
     (argument_witness k slots suffix)
     (ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.witness
       [Pair A q](map(fun p=>Pair(fst p)(snd p))slots)))as H.
   unfold cons_native,ConsTerm,PairTerm in H;rewrite !lift_closed_zero in H.
   eapply beta_trans;[exact H|].
   pose proof(ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.extract_constructor_beta
      ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field
      (quote(encode_nat k))(quote A)(quote q)(quote(list_code(output_codes slots++suffix)))
      (ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness k)
      (generation4 A)(generation4 q)(generation4(list_code(output_codes slots++suffix))))as Hchild.
   unfold extract_term,field_term,output_terms in Hchild;
    cbn[nth ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.field_index]in Hchild.
   unfold SourceTerm,ProofTerm,ConsTerm,LogTerm,NilTerm,PairTerm in Hchild;
    rewrite !lift_closed_zero in Hchild.
   pose proof(@cons_congruence 0 _ _ _ _ Hchild(IH true))as Htail.
   unfold ConsTerm,PairTerm in Htail;try rewrite !lift_closed_zero in Htail;exact Htail.
 - pose proof(@cons_constructor_beta 0 false
     (quote(encode_nat k))(quote(source_code k))
     (quote(ResourceTyping.ResourceTyping.rvar A))(quote(list_code(input_codes slots)))
     (quote(list_code(q::output_codes slots++suffix)))(quote q)(quote(log_code[(A,q)]))
     (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
     (quote(log_code slots))(quote(list_code suffix))(quote(log_code((A,q)::slots)))
     (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.witness
       k A q(output_codes slots++suffix))
     (argument_witness k slots suffix)
     (ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.witness
       [Pair A q](map(fun p=>Pair(fst p)(snd p))slots)))as H.
   unfold cons_native,ConsTerm,PairTerm in H;rewrite !lift_closed_zero in H.
   eapply beta_trans;[exact H|].
   exact(IH false).
Qed.
End ResourceSubstitutionArgumentProjectionRealization.
Print Assumptions ResourceSubstitutionArgumentProjectionRealization.nil_constructor_beta.
Print Assumptions ResourceSubstitutionArgumentProjectionRealization.cons_constructor_beta.
Print Assumptions ResourceSubstitutionArgumentProjectionRealization.argument_projection_beta.
Print Assumptions ResourceSubstitutionArgumentProjectionRealization.standard_projection_typed.
