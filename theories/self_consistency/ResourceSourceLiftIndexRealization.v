(** Executable standard cutoff witnesses, with the same binary encoding and
    shift_index function used by original annotated Context.wr coverage. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftIndex ResourceSourceLiftBinaryRealization ResourceAnalysisShift
  NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceSourceLiftIndexRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.
Definition At(k i j:closed_term) := app(app(app lifting k)i)j.
Definition zero_application i j h := NamedBeta.NamedBeta.apply_spine zero[i;j;h].
Lemma zero_application_typed i j h : Typed ε i carrier -> Typed ε j carrier ->
  Typed ε h(SuccTerm i j) -> Typed ε(zero_application i j h)(At(atom NZero)i j).
Proof.
 intros Hi Hj Hh;unfold zero_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=zero_args)(e:=fun _=>None)
   (F:=zero_type)(body:=Lift ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero(NVar 10)(NVar 11)).
 - unfold zero_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hi|exact Hj|exact Hh]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate (npis zero_args(Lift ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero(NVar 10)(NVar 11))) eq_refl).
 - reflexivity.
 - exact zero_typed.
Qed.
Definition bound_application k kp h := NamedBeta.NamedBeta.apply_spine bound[k;kp;h].
Lemma bound_application_typed k kp h : Typed ε k carrier -> Typed ε kp carrier ->
  Typed ε h(SuccTerm k kp) ->
  Typed ε(bound_application k kp h)(At kp(atom NZero)(atom NZero)).
Proof.
 intros Hk Hkp Hh;unfold bound_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=bound_args)(e:=fun _=>None)
   (F:=bound_type)(body:=Lift(NVar 11)ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero
     ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero).
 - unfold bound_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hkp|exact Hh]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate (npis bound_args(Lift(NVar 11)ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero ResourceSourceLiftBinary.ResourceSourceLiftBinary.Zero)) eq_refl).
 - reflexivity.
 - exact bound_typed.
Qed.
Definition step_application k i j kp ip jp hk hi hj h :=
  NamedBeta.NamedBeta.apply_spine step[k;i;j;kp;ip;jp;hk;hi;hj;h].
Lemma step_application_typed k i j kp ip jp hk hi hj h :
  Typed ε k carrier -> Typed ε i carrier -> Typed ε j carrier ->
  Typed ε kp carrier -> Typed ε ip carrier -> Typed ε jp carrier ->
  Typed ε hk(SuccTerm k kp) -> Typed ε hi(SuccTerm i ip) -> Typed ε hj(SuccTerm j jp) ->
  Typed ε h(At k i j) -> Typed ε(step_application k i j kp ip jp hk hi hj h)(At kp ip jp).
Proof.
 intros Hk Hi Hj Hkp Hip Hjp Hhk Hhi Hhj Hh;unfold step_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=step_args)(e:=fun _=>None)
   (F:=step_type)(body:=Lift(NVar 13)(NVar 14)(NVar 15)).
 - unfold step_args,step_codes,step_edges;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hi|exact Hj|exact Hkp|exact Hip|exact Hjp|exact Hhk|exact Hhi|exact Hhj|exact Hh]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate (npis step_args(Lift(NVar 13)(NVar 14)(NVar 15))) eq_refl).
 - reflexivity.
 - exact step_typed.
Qed.

Fixpoint witness k i : closed_term := match k with
 |0=>zero_application(quote(encode_nat i))(quote(encode_nat(S i)))(natural_successor_witness i)
 |S k=>match i with
   |0=>bound_application(quote(encode_nat k))(quote(encode_nat(S k)))(natural_successor_witness k)
   |S i=>step_application(quote(encode_nat k))(quote(encode_nat i))
     (quote(encode_nat(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i)))
     (quote(encode_nat(S k)))(quote(encode_nat(S i)))
     (quote(encode_nat(S(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i))))
     (natural_successor_witness k)(natural_successor_witness i)
     (natural_successor_witness(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i))(witness k i)
   end end.
Theorem witness_typed k i : Typed ε(witness k i)
  (At(quote(encode_nat k))(quote(encode_nat i))
    (quote(encode_nat(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i)))).
Proof.
 revert i;induction k as[|k IH];intro i.
 - cbn[witness ResourceAnalysisShift.ResourceAnalysisShift.shift_index].
   apply zero_application_typed;auto using quote_typed,natural_successor_witness_typed.
 - destruct i as[|i];cbn[witness ResourceAnalysisShift.ResourceAnalysisShift.shift_index].
   + apply bound_application_typed;auto using quote_typed,natural_successor_witness_typed.
   + apply step_application_typed;auto using quote_typed,natural_successor_witness_typed.
Qed.
End ResourceSourceLiftIndexRealization.
Print Assumptions ResourceSourceLiftIndexRealization.step_application_typed.
Print Assumptions ResourceSourceLiftIndexRealization.witness_typed.
