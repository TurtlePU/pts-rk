(** Standard execution of every finite list of selected-variable occurrences.
    Each slot retains its own label and opaque proof; native append witnesses
    concatenate the literal use logs and the supplied suffix is untouched. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier ResourceTyping
  ResourceSubstitutionTransform ResourceSubstitutionArguments
  ResourceSubstitutionListsRealization ResourceSubstitutionNativeSelectedRealization
  NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceSubstitutionArgumentsRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSubstitutionArguments.ResourceSubstitutionArguments
  ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.

Definition At (k m ds stream outs used rest:closed_term) :=
 NamedBeta.NamedBeta.apply_spine family[k;m;ds;stream;outs;used;rest].
Definition nil_application k m stream gk gm gs :=
 NamedBeta.NamedBeta.apply_spine nil[k;m;stream;gk;gm;gs].
Lemma nil_application_typed k m stream gk gm gs :
 Typed ε k carrier -> Typed ε m carrier -> Typed ε stream carrier ->
 Typed ε gk(app gen k) -> Typed ε gm(app gen m) -> Typed ε gs(app gen stream) ->
 Typed ε(nil_application k m stream gk gm gs)
   (At k m(atom GEmpty)stream(atom GEmpty)(atom GEmpty)stream).
Proof.
 intros Hk Hm Hs Hgk Hgm Hgs;unfold nil_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=nil_args)(e:=fun _=>None)
   (F:=nil_type)(body:=napps(NClosed family)nil_outputs).
 - unfold nil_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hm|exact Hs|exact Hgk|exact Hgm|exact Hgs]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     nil_outputs Nil ResourceSubstitutionLists.ResourceSubstitutionLists.Nil napps].
   try rewrite !lift_closed_zero;reflexivity.
 - exact nil_typed.
Qed.
Definition cons_application k m q ds stream out used mid outs tailused rest log hc ht hl :=
 NamedBeta.NamedBeta.apply_spine cons
  [k;m;q;ds;stream;out;used;mid;outs;tailused;rest;log;hc;ht;hl].
Lemma cons_application_typed k m q ds stream out used mid outs tailused rest log hc ht hl :
 Typed ε k carrier -> Typed ε m carrier -> Typed ε q carrier -> Typed ε ds carrier ->
 Typed ε stream carrier -> Typed ε out carrier -> Typed ε used carrier -> Typed ε mid carrier ->
 Typed ε outs carrier -> Typed ε tailused carrier -> Typed ε rest carrier -> Typed ε log carrier ->
 Typed ε hc(ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.frame_term
   k m q stream out used mid) ->
 Typed ε ht(At k m ds mid outs tailused rest) ->
 Typed ε hl(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.At used tailused log) ->
 Typed ε(cons_application k m q ds stream out used mid outs tailused rest log hc ht hl)
  (At k m(ConsTerm q ds)stream(ConsTerm out outs)log rest).
Proof.
 intros Hk Hm Hq Hd Hs Ho Hu Hmid Hos Htu Hr Hl Hc Ht Ha;unfold cons_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=cons_args)(e:=fun _=>None)
   (F:=cons_type)(body:=napps(NClosed family)cons_outputs).
 - unfold cons_args,cons_codes;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hm|exact Hq|exact Hd|exact Hs|exact Ho|exact Hu|
       exact Hmid|exact Hos|exact Htu|exact Hr|exact Hl|exact Hc|exact Ht|exact Ha]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     cons_outputs Cons ResourceSubstitutionLists.ResourceSubstitutionLists.Cons Node napps].
   try rewrite !lift_closed_zero;reflexivity.
 - exact cons_typed.
Qed.

Definition source_code k := Pair(Atom TVar)(encode_nat k).
Definition input_codes (slots:list(code*code)) :=
 map(fun p=>ResourceTyping.ResourceTyping.rvar(fst p))slots.
Definition output_codes (slots:list(code*code)) := map snd slots.
Fixpoint argument_witness k (slots:list(code*code)) (suffix:list code) : closed_term :=
 match slots with
 |[]=>nil_application(quote(encode_nat k))(quote(source_code k))(quote(list_code suffix))
   (generation4(encode_nat k))(generation4(source_code k))(generation4(list_code suffix))
 |(A,q)::slots=>cons_application(quote(encode_nat k))(quote(source_code k))
   (quote(ResourceTyping.ResourceTyping.rvar A))(quote(list_code(input_codes slots)))
   (quote(list_code(q::output_codes slots++suffix)))(quote q)(quote(log_code[(A,q)]))
   (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
   (quote(log_code slots))(quote(list_code suffix))(quote(log_code((A,q)::slots)))
   (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.witness
     k A q(output_codes slots++suffix))
   (argument_witness k slots suffix)
   (ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.witness
     [Pair A q](map(fun p=>Pair(fst p)(snd p))slots))
 end.
Theorem argument_witness_typed k slots suffix : Typed ε(argument_witness k slots suffix)
 (At(quote(encode_nat k))(quote(source_code k))(quote(list_code(input_codes slots)))
  (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
  (quote(log_code slots))(quote(list_code suffix))).
Proof.
 induction slots as[|[A q]slots IH].
 - apply nil_application_typed;auto using quote_typed,generation4_typed.
 - change (Typed ε(argument_witness k((A,q)::slots)suffix)
   (At(quote(encode_nat k))(quote(source_code k))
    (ConsTerm(quote(ResourceTyping.ResourceTyping.rvar A))(quote(list_code(input_codes slots))))
    (quote(list_code(q::output_codes slots++suffix)))
    (ConsTerm(quote q)(quote(list_code(output_codes slots))))
    (quote(log_code((A,q)::slots)))(quote(list_code suffix)))).
   cbn[argument_witness];apply cons_application_typed;auto using quote_typed.
   + apply ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.witness_typed.
   + exact(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.witness_typed
       [Pair A q](map(fun p=>Pair(fst p)(snd p))slots)).
Qed.

Lemma walk_list_cons_success visit q ds stream out used mid outs tailused rest :
 visit q stream=ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done out used mid ->
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list visit ds mid=
   ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done outs tailused rest ->
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list visit
   (ResourceTyping.ResourceTyping.rcons q ds)stream=
   ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done
     (ResourceTyping.ResourceTyping.rcons out outs)(used++tailused)rest.
Proof.
 intros Hq Hds;cbn[ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list
   ResourceTyping.ResourceTyping.rcons];now rewrite Hq,Hds.
Qed.
Theorem walk_arguments k n(i:Fin n) slots suffix : fin_number i=k ->
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list
  (ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i))
  (list_code(input_codes slots))(output_codes slots++suffix)=
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done
  (list_code(output_codes slots))slots suffix.
Proof.
 intro E;induction slots as[|[A q]slots IH];[reflexivity|].
 change(ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list
   (ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i))
   (ResourceTyping.ResourceTyping.rcons(ResourceTyping.ResourceTyping.rvar A)(list_code(input_codes slots)))
   (q::output_codes slots++suffix)=
   ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done
    (ResourceTyping.ResourceTyping.rcons q(list_code(output_codes slots)))([(A,q)]++slots)suffix).
 eapply walk_list_cons_success;[|exact IH].
 now apply ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_variable_selected.
Qed.
Theorem walk_arguments_realized k n(i:Fin n) slots suffix : fin_number i=k ->
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_list
  (ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i))
  (list_code(input_codes slots))(output_codes slots++suffix)=
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done
  (list_code(output_codes slots))slots suffix /\
 Typed ε(argument_witness k slots suffix)
 (At(quote(encode_nat k))(quote(encode_term(var i)))(quote(list_code(input_codes slots)))
  (quote(list_code(output_codes slots++suffix)))(quote(list_code(output_codes slots)))
  (quote(log_code slots))(quote(list_code suffix))).
Proof.
 intro E;split;[now apply walk_arguments|].
 rewrite <-E;apply argument_witness_typed.
Qed.
End ResourceSubstitutionArgumentsRealization.
Print Assumptions ResourceSubstitutionArgumentsRealization.cons_application_typed.
Print Assumptions ResourceSubstitutionArgumentsRealization.argument_witness_typed.
Print Assumptions ResourceSubstitutionArgumentsRealization.walk_arguments_realized.
