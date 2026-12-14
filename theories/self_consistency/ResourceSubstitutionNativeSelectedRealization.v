(** Standard selected-variable execution, with exact agreement to the pure
    worker. Arbitrary raw labels/replacements/suffixes are covered; acceptance
    and original source scope are separate from this operational clause. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftBinaryRealization ResourceSubstitutionNativeSelected
  ResourceSubstitutionNativeSelectedConsumers ResourceSubstitutionListsRealization
  ResourceSubstitutionTransform NamedBeta NamedTemplates.
Import ListNotations.
Module ResourceSubstitutionNativeSelectedRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSubstitutionNativeSelected.ResourceSubstitutionNativeSelected
  ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.

Definition NilTerm {n} : Term nat n := lift_closed(atom GEmpty).
Definition ConsTerm {n}(x xs:Term nat n) :=
  PairTerm(lift_closed(atom GExtend))(PairTerm x xs).
Definition SourceTerm {n}(k:Term nat n) := PairTerm(lift_closed(atom TVar))k.
Definition ProofTerm {n}(A:Term nat n) := PairTerm(lift_closed(atom CVar))A.
Definition LogTerm {n}(A q:Term nat n) := ConsTerm(PairTerm A q)NilTerm.
Definition output_terms {n}(k A q tail:Term nat n) :=
  [k;SourceTerm k;ProofTerm A;ConsTerm q tail;q;LogTerm A q;tail].
Definition frame_term {n}(k m d stream out used rest:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed family)[k;m;d;stream;out;used;rest].
Definition constructor_term {n}(k A q tail hn hA hq ht:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed constructor)[k;A;q;tail;hn;hA;hq;ht].
Definition extract_term {n} f(k A q tail hn hA hq ht:Term nat n) :=
  NamedBeta.NamedBeta.apply_spine(lift_closed(extract f))
  (output_terms k A q tail++[constructor_term k A q tail hn hA hq ht]).
Definition field_term {n} f(k A q tail:Term nat n) :=
  nth(field_index f)(output_terms k A q tail)NilTerm.

Theorem constructor_application k A q tail hn hA hq ht :
 Typed ε k carrier -> Typed ε A carrier -> Typed ε q carrier -> Typed ε tail carrier ->
 Typed ε hn(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.NumTerm k) ->
 Typed ε hA(app gen A) -> Typed ε hq(app gen q) -> Typed ε ht(app gen tail) ->
 Typed ε(constructor_term k A q tail hn hA hq ht)
   (frame_term k(SourceTerm k)(ProofTerm A)(ConsTerm q tail)q(LogTerm A q)tail).
Proof.
 intros Hk HA Hq Htail Hn HGA HGq HGtail.
 unfold constructor_term;rewrite lift_closed_zero.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=args)(e:=fun _=>None)
   (F:=constructor_type)(body:=napps(NClosed family)outputs).
 - unfold args,payloads,guards;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact HA|exact Hq|exact Htail|exact Hn|exact HGA|exact HGq|exact HGtail]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate (npis args(napps(NClosed family)outputs))eq_refl).
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     napps outputs SourceVariable ProofVariable Cons LogOne Nil Node].
   unfold frame_term,SourceTerm,ProofTerm,ConsTerm,LogTerm,NilTerm,PairTerm;
   rewrite !lift_closed_zero;reflexivity.
 - exact constructor_typed.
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
 extract_term f v0 v1 v2 v3 v4 v5 v6 v7 =ᵝ field_term f v0 v1 v2 v3.
Proof. destruct f;apply(RkEval.convert_equal_sound 2048);vm_compute;reflexivity. Qed.
Theorem extract_constructor_beta {n} f(k A q tail hn hA hq ht:Term nat n) :
 extract_term f k A q tail hn hA hq ht =ᵝ field_term f k A q tail.
Proof.
 pose proof(replace_equiv(fin_match k(fin_match A(fin_match q(fin_match tail
   (fin_match hn(fin_match hA(fin_match hq(fin_match ht(fun i:Fin 0=>match i with end)))))))))
   _ _(extract_constructor_schema f))as H.
 destruct f;unfold extract_term,constructor_term,field_term,output_terms,
   SourceTerm,ProofTerm,ConsTerm,LogTerm,NilTerm,PairTerm,
   v0,v1,v2,v3,v4,v5,v6,v7 in *;
 cbn[NamedBeta.NamedBeta.apply_spine List.app nth field_index]in *;
 structural_substitution_in H;exact H.
Qed.

Definition witness k A q qs := constructor_term(quote(encode_nat k))(quote A)(quote q)
 (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))
 (ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness k)
 (generation4 A)(generation4 q)
 (generation4(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs)).
Theorem witness_typed k A q qs : Typed ε(witness k A q qs)
 (frame_term(quote(encode_nat k))(quote(Pair(Atom TVar)(encode_nat k)))
  (quote(ResourceTyping.ResourceTyping.rvar A))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code(q::qs)))
  (quote q)
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.log_code[(A,q)]))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))).
Proof.
 apply constructor_application;auto using quote_typed,generation4_typed,
   ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed.
Qed.
Theorem walk_selected_realized k n(i:Fin n) A q qs : fin_number i=k ->
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk k(var i)
   (ResourceTyping.ResourceTyping.rvar A)(q::qs)=
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.Done q[(A,q)]qs /\
 Typed ε(witness k A q qs)
 (frame_term(quote(encode_nat k))(quote(encode_term(var i)))
  (quote(ResourceTyping.ResourceTyping.rvar A))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code(q::qs)))
  (quote q)
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.log_code[(A,q)]))
  (quote(ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.list_code qs))).
Proof.
 intro H;split.
 - exact(ResourceSubstitutionTransform.ResourceSubstitutionTransform.walk_variable_selected k n i A q qs H).
 - rewrite <-H;apply witness_typed.
Qed.
End ResourceSubstitutionNativeSelectedRealization.
Print Assumptions ResourceSubstitutionNativeSelectedRealization.constructor_application.
Print Assumptions ResourceSubstitutionNativeSelectedRealization.extract_constructor_beta.
Print Assumptions ResourceSubstitutionNativeSelectedRealization.witness_typed.
Print Assumptions ResourceSubstitutionNativeSelectedRealization.walk_selected_realized.
