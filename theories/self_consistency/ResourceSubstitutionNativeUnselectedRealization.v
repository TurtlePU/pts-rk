(** Standard unselected-variable execution. The index edge is constructed in
    the inverse position, and original push/subst_at supplies the scoped output
    variable. Generation is not used as a scope or no-junk principle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftIndexRealization ResourceSubstitutionNativeUnselected
  ResourceSubstitutionNativeUnselectedConsumers ResourceSubstitutionListsRealization
  ResourceSubstitutionTransform ResourceSubstitutionSplice ResourceAnalysisShift
  ScopeRealization NamedBeta NamedTemplates.
Import ListNotations.
Module ResourceSubstitutionNativeUnselectedRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSubstitutionNativeUnselected.ResourceSubstitutionNativeUnselected
  ResourceSubstitutionNativeUnselectedConsumers.ResourceSubstitutionNativeUnselectedConsumers.

Definition NilTerm {n} : Term nat n := lift_closed(atom GEmpty).
Definition SourceTerm {n}(i:Term nat n) := PairTerm(lift_closed(atom TVar))i.
Definition ProofTerm {n}(A:Term nat n) := PairTerm(lift_closed(atom CVar))A.
Definition output_terms {n}(k i j A stream:Term nat n) :=
  [k;SourceTerm i;SourceTerm j;ProofTerm A;stream;ProofTerm A;NilTerm;stream].
Definition frame_term {n}(k m m' d stream out used rest:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed family)[k;m;m';d;stream;out;used;rest].
Definition constructor_term {n}(k i j A stream edge gA gs:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed constructor)[k;i;j;A;stream;edge;gA;gs].
Definition field_term {n} f(k i j A stream:Term nat n) :=
  nth(field_index f)(output_terms k i j A stream)NilTerm.
Definition extract_term {n} f(k m m' d stream out used rest h:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed(extract f))[k;m;m';d;stream;out;used;rest;h].
Definition generation_term {n} f(k m m' d stream out used rest h:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed(generation f))[k;m;m';d;stream;out;used;rest;h].

Theorem constructor_application k i j A stream edge gA gs :
 Typed ε k carrier -> Typed ε i carrier -> Typed ε j carrier ->
 Typed ε A carrier -> Typed ε stream carrier ->
 Typed ε edge(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At k j i) ->
 Typed ε gA(app gen A) -> Typed ε gs(app gen stream) ->
 Typed ε(constructor_term k i j A stream edge gA gs)
   (frame_term k(SourceTerm i)(SourceTerm j)(ProofTerm A)stream(ProofTerm A)NilTerm stream).
Proof.
 intros Hk Hi Hj HA Hs He HGA HGs.
 unfold constructor_term;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=args)(e:=fun _=>None)
   (F:=constructor_type)(body:=napps(NClosed family)outputs).
 - unfold args,payloads,guards;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hi|exact Hj|exact HA|exact Hs|exact He|exact HGA|exact HGs]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate(npis args(napps(NClosed family)outputs))eq_refl).
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     napps outputs SourceVariable ProofVariable Nil Node].
   unfold frame_term,SourceTerm,ProofTerm,NilTerm,PairTerm;
   rewrite !lift_closed_zero;reflexivity.
 - exact constructor_typed.
Qed.

Theorem extract_application f k m m' d stream out used rest h :
 Typed ε k carrier -> Typed ε m carrier -> Typed ε m' carrier -> Typed ε d carrier ->
 Typed ε stream carrier -> Typed ε out carrier -> Typed ε used carrier -> Typed ε rest carrier ->
 Typed ε h(frame_term k m m' d stream out used rest) ->
 Typed ε(extract_term f k m m' d stream out used rest h)carrier.
Proof.
 intros Hk Hm Hm' Hd Hs Ho Hu Hr Hh;unfold extract_term;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=endpoints)(e:=fun _=>None)
   (F:=extract_type)(body:=C).
 - unfold endpoints,indices;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [reflexivity|first[exact Hk|exact Hm|exact Hm'|exact Hd|exact Hs|exact Ho|exact Hu|exact Hr|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact(extract_typed f).
Qed.
Theorem generation_application f k m m' d stream out used rest h :
 Typed ε k carrier -> Typed ε m carrier -> Typed ε m' carrier -> Typed ε d carrier ->
 Typed ε stream carrier -> Typed ε out carrier -> Typed ε used carrier -> Typed ε rest carrier ->
 Typed ε h(frame_term k m m' d stream out used rest) ->
 Typed ε(generation_term f k m m' d stream out used rest h)
   (app gen(nth(field_index f)[k;m;m';d;stream;out;used;rest]NilTerm)).
Proof.
 intros Hk Hm Hm' Hd Hs Ho Hu Hr Hh;unfold generation_term;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=endpoints)(e:=fun _=>None)
   (F:=generation_type f)(body:=G(NVar(field_index f))).
 - unfold endpoints,indices;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [reflexivity|first[exact Hk|exact Hm|exact Hm'|exact Hd|exact Hs|exact Ho|exact Hu|exact Hr|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct f;reflexivity.
 - exact(generation_typed f).
Qed.

Definition v0 : Term nat 8 := var fzero.
Definition v1 : Term nat 8 := var(fsucc fzero).
Definition v2 : Term nat 8 := var(fsucc(fsucc fzero)).
Definition v3 : Term nat 8 := var(fsucc(fsucc(fsucc fzero))).
Definition v4 : Term nat 8 := var(fsucc(fsucc(fsucc(fsucc fzero)))).
Definition v5 : Term nat 8 := var(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))).
Definition v6 : Term nat 8 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))).
Definition v7 : Term nat 8 := var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))).
Lemma extract_constructor_schema f :
 extract_term f v0(SourceTerm v1)(SourceTerm v2)(ProofTerm v3)v4(ProofTerm v3)NilTerm v4
   (constructor_term v0 v1 v2 v3 v4 v5 v6 v7)=ᵝ field_term f v0 v1 v2 v3 v4.
Proof. destruct f;apply(RkEval.convert_equal_sound 2048);vm_compute;reflexivity. Qed.
Theorem extract_constructor_beta {n} f(k i j A stream edge gA gs:Term nat n) :
 extract_term f k(SourceTerm i)(SourceTerm j)(ProofTerm A)stream(ProofTerm A)NilTerm stream
   (constructor_term k i j A stream edge gA gs)=ᵝ field_term f k i j A stream.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match i(fin_match j(fin_match A
   (fin_match stream(fin_match edge(fin_match gA(fin_match gs(fun x:Fin 0=>match x with end)))))))))
   _ _(extract_constructor_schema f))as H.
 destruct f;unfold extract_term,constructor_term,field_term,output_terms,
   SourceTerm,ProofTerm,NilTerm,PairTerm,v0,v1,v2,v3,v4,v5,v6,v7 in *;
 cbn[NamedBeta.NamedBeta.apply_spine nth field_index]in *;
 structural_substitution_in H;exact H.
Qed.

Lemma shift_lower_index k i : i<>k ->
 ResourceAnalysisShift.ResourceAnalysisShift.shift_index k
   (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i)=i.
Proof.
 revert i;induction k as[|k IH];intros[|i]H.
 - contradiction.
 - reflexivity.
 - reflexivity.
 - rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index_succ by lia.
   cbn[ResourceAnalysisShift.ResourceAnalysisShift.shift_index];f_equal;apply IH;lia.
Qed.
Definition inverse_index_witness k i :=
 ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k
  (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i).
Theorem inverse_index_witness_typed k i : i<>k ->
 Typed ε(inverse_index_witness k i)
 (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At
  (quote(encode_nat k))
  (quote(encode_nat(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i)))
  (quote(encode_nat i))).
Proof.
 intro H;unfold inverse_index_witness.
 pose proof(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed k
  (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i))as E.
 now rewrite(shift_lower_index k i H)in E.
Qed.

Definition standard_fields k i A stream :=
 [encode_nat k;Pair(Atom TVar)(encode_nat i);
  Pair(Atom TVar)(encode_nat(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i));
  ResourceTyping.ResourceTyping.rvar A;stream;ResourceTyping.ResourceTyping.rvar A;Atom GEmpty;stream].
Definition witness k i A stream :=
 constructor_term(quote(encode_nat k))(quote(encode_nat i))
 (quote(encode_nat(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i)))
 (quote A)(quote stream)(inverse_index_witness k i)(generation4 A)(generation4 stream).
Theorem witness_typed k i A stream : i<>k ->
 Typed ε(witness k i A stream)
 (frame_term(quote(encode_nat k))(quote(Pair(Atom TVar)(encode_nat i)))
  (quote(Pair(Atom TVar)(encode_nat(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i))))
  (quote(ResourceTyping.ResourceTyping.rvar A))(quote stream)
  (quote(ResourceTyping.ResourceTyping.rvar A))(quote(Atom GEmpty))(quote stream)).
Proof.
 intro H;apply constructor_application;auto using quote_typed,generation4_typed,inverse_index_witness_typed.
Qed.
Definition standard_generation f k i A stream :=
 NamedBeta.NamedBeta.apply_spine(generation f)
  (map quote(standard_fields k i A stream)++[witness k i A stream]).
Definition standard_projection f k i A stream :=
 NamedBeta.NamedBeta.apply_spine(extract f)
  (map quote(standard_fields k i A stream)++[witness k i A stream]).
Theorem standard_generation_typed f k i A stream : i<>k ->
 Typed ε(standard_generation f k i A stream)
  (app gen(quote(nth(field_index f)(standard_fields k i A stream)(Atom GEmpty)))).
Proof.
 intro H;unfold standard_generation,standard_fields;cbn[map List.app].
 pose proof(generation_application f _ _ _ _ _ _ _ _ _
  (quote_typed _)(quote_typed _)(quote_typed _)(quote_typed _)
  (quote_typed _)(quote_typed _)(quote_typed _)(quote_typed _)(witness_typed k i A stream H))as E.
 unfold generation_term in E;rewrite lift_closed_zero in E;destruct f;exact E.
Qed.
Theorem standard_projection_typed f k i A stream : i<>k ->
 Typed ε(standard_projection f k i A stream)carrier.
Proof.
 intro H;unfold standard_projection,standard_fields;cbn[map List.app].
 pose proof(extract_application f _ _ _ _ _ _ _ _ _
  (quote_typed _)(quote_typed _)(quote_typed _)(quote_typed _)
  (quote_typed _)(quote_typed _)(quote_typed _)(quote_typed _)(witness_typed k i A stream H))as E.
 unfold extract_term in E;rewrite lift_closed_zero in E;exact E.
Qed.
Theorem standard_projection_beta f k i A stream :
 standard_projection f k i A stream =ᵝ
 quote(nth(field_index f)(standard_fields k i A stream)(Atom GEmpty)).
Proof.
 pose proof(extract_constructor_beta f(quote(encode_nat k))(quote(encode_nat i))
  (quote(encode_nat(ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k i)))
  (quote A)(quote stream)(inverse_index_witness k i)(generation4 A)(generation4 stream))as H.
 unfold standard_projection,standard_fields;cbn[map List.app].
 unfold extract_term in H;rewrite lift_closed_zero in H.
 destruct f;exact H.
Qed.

Theorem walk_other_realized k n(u:Term nat n)(i:Fin(S(k+n))) A qs :
 fin_number i<>k -> exists j:Fin(k+n),
 @push nat k n u i=var j /\ @subst_at nat k n(var i)u=var j /\
 fin_number j=ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index k(fin_number i) /\
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i)(ResourceTyping.ResourceTyping.rvar A)qs=
  ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done(ResourceTyping.ResourceTyping.rvar A)[]qs /\
 Typed ε(witness k(fin_number i)A
   (ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))
  (frame_term(quote(encode_nat k))(quote(encode_term(var i)))(quote(encode_term(var j)))
   (quote(ResourceTyping.ResourceTyping.rvar A))
   (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))
   (quote(ResourceTyping.ResourceTyping.rvar A))(quote(Atom GEmpty))
   (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))) /\
 Typed ε(ScopeRealization.ScopeRealization.scope_witness(var i))
  (ScopeRealization.ScopeRealization.ScopeTerm(InternalCarrier.InternalCarrier.quote(encode_nat(S(k+n))))
   (InternalCarrier.InternalCarrier.quote(encode_term(var i)))) /\
 Typed ε(ScopeRealization.ScopeRealization.scope_witness(var j))
  (ScopeRealization.ScopeRealization.ScopeTerm(InternalCarrier.InternalCarrier.quote(encode_nat(k+n)))
   (InternalCarrier.InternalCarrier.quote(encode_term(var j)))).
Proof.
 intro H;destruct(ResourceSubstitutionTransform.ResourceSubstitutionTransform.push_other k n u i H)
  as[j[Hp Hj]];exists j;split;[exact Hp|];split;[exact Hp|];split;[exact Hj|];split.
 - apply ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_variable_other;exact H.
 - split.
   + cbn[encode_term];rewrite Hj;apply witness_typed;exact H.
   + split;apply ScopeRealization.ScopeRealization.scope_witness_typed.
Qed.
End ResourceSubstitutionNativeUnselectedRealization.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.constructor_application.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.generation_application.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.extract_constructor_beta.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.inverse_index_witness_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.witness_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.standard_generation_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.standard_projection_typed.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.standard_projection_beta.
Print Assumptions ResourceSubstitutionNativeUnselectedRealization.walk_other_realized.
