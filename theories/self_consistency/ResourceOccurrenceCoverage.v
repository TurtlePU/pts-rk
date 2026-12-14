(** All-raw coverage for the independently generated native occurrence frame.
    Successful decomposition constructs the frame and all of its generation
    fields. Failure remains explicit. No resource validity follows from shape. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRCheck DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceOccurrenceRaw ResourceOccurrenceNative NamedBeta NamedTemplates.
Import ListNotations.
Module ResourceOccurrenceCoverage.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module Raw := ResourceOccurrenceRaw.ResourceOccurrenceRaw.
Module N := ResourceOccurrenceNative.ResourceOccurrenceNative.
Module NB := NamedBeta.NamedBeta.
Module NT := NamedTemplates.NamedTemplates.

Ltac shape_typing :=
  first [assumption | lazymatch goal with
    | |- Typed ε (BC.PairTerm ?x ?y) _ => apply (BC.pair_application x y);shape_typing
    | |- Typed ε (lift_closed(BC.atom ?t)) _ => rewrite lift_closed_zero;exact(BC.atom_typed t)
    | |- Typed ε (BC.atom ?t) _ => exact(BC.atom_typed t)
    end].
Definition Frame (i o:closed_term) := app(app N.frame i)o.
Lemma input_typed A B k d1 d2 :
  Typed ε A BC.carrier -> Typed ε B BC.carrier -> Typed ε k BC.carrier ->
  Typed ε d1 BC.carrier -> Typed ε d2 BC.carrier ->
  Typed ε (N.input_native A B k d1 d2) BC.carrier.
Proof.
  intros;unfold N.input_native,N.application_native,N.abstraction_native,
    N.variable_native,N.two_native,N.single_native,N.cons_native,N.nil_native;
    shape_typing.
Qed.
Lemma output_typed k d1 d2 :
  Typed ε k BC.carrier -> Typed ε d1 BC.carrier -> Typed ε d2 BC.carrier ->
  Typed ε (N.output_native k d1 d2) BC.carrier.
Proof.
  intros;unfold N.output_native,N.application_native,N.single_native,N.cons_native,N.nil_native;
    shape_typing.
Qed.
Lemma frame_sorted i o : Typed ε i BC.carrier -> Typed ε o BC.carrier ->
  Typed ε (Frame i o) (𝓤 8).
Proof.
  intros Hi Ho;unfold Frame;eapply arrow_application;[|exact Ho].
  eapply arrow_application;[exact N.frame_sorted|exact Hi].
Qed.

Definition constructor_type := close(npis(N.payloads++N.guards)
  (napps(NClosed N.frame)[N.input_at;N.output_at]))eq_refl.
Theorem constructor_type_sorted : Typed ε constructor_type (𝓤 8).
Proof. RkCheck.certify_with 2048. Qed.
Lemma constructor_type_beta : N.frame_constructor_type =ᵝ constructor_type.
Proof.
  do 10 (apply beta_pi;[reflexivity|]).
  symmetry;apply RkEval.reduction_equiv;apply(RkEval.whnf_sound 2);vm_compute;reflexivity.
Qed.
Theorem constructor_typed : Typed ε N.frame_constructor constructor_type.
Proof. exact(tConv N.frame_constructor_typed constructor_type_sorted constructor_type_beta). Qed.

Theorem constructor_application A B k d1 d2 gA gB gk g1 g2 :
  Typed ε A BC.carrier -> Typed ε B BC.carrier -> Typed ε k BC.carrier ->
  Typed ε d1 BC.carrier -> Typed ε d2 BC.carrier ->
  Typed ε gA(app BC.gen A) -> Typed ε gB(app BC.gen B) ->
  Typed ε gk(app BC.gen k) -> Typed ε g1(app BC.gen d1) -> Typed ε g2(app BC.gen d2) ->
  Typed ε (N.constructor_native A B k d1 d2 gA gB gk g1 g2)
    (Frame(N.input_native A B k d1 d2)(N.output_native k d1 d2)).
Proof.
  intros HA HB Hk H1 H2 HGA HGB HGk HG1 HG2.
  unfold N.constructor_native;rewrite lift_closed_zero.
  change(Typed ε (NB.apply_spine N.frame_constructor [A;B;k;d1;d2;gA;gB;gk;g1;g2])
    (Frame(N.input_native A B k d1 d2)(N.output_native k d1 d2))).
  eapply NB.named_spine_application with(fields:=N.payloads++N.guards)
    (e:=fun _=>None)(F:=constructor_type)
    (body:=napps(NClosed N.frame)[N.input_at;N.output_at]).
  - unfold N.payloads,N.guards;cbn[List.app].
    repeat(eapply NB.named_spine_cons;[reflexivity|
      first[exact HA|exact HB|exact Hk|exact H1|exact H2|
        exact HGA|exact HGB|exact HGk|exact HG1|exact HG2]|]);constructor.
  - unfold constructor_type;
    match goal with |- NT.evaluate ?t ?env = _ =>
      rewrite(NT.evaluate_close t eq_refl 0 env),lift_closed_zero;reflexivity end.
  - cbn[napps fold_left N.input_at N.output_at N.Input N.Output
      N.Application N.Abstraction N.VarNode N.Two N.Single N.Cons N.Nil N.Atom
      N.Node BC.Node NT.evaluate NT.update];
    rewrite !lift_closed_zero;reflexivity.
  - exact constructor_typed.
Qed.

Theorem quote_frame_typed A B k d1 d2 :
  Typed ε (N.quote_frame A B k d1 d2)
    (Frame(BC.quote(Raw.input A B k d1 d2))(BC.quote(Raw.output k d1 d2))).
Proof.
  exact(constructor_application (BC.quote A)(BC.quote B)(BC.quote k)(BC.quote d1)(BC.quote d2)
    (BC.generation4 A)(BC.generation4 B)(BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2)
    (BC.quote_typed A)(BC.quote_typed B)(BC.quote_typed k)(BC.quote_typed d1)(BC.quote_typed d2)
    (BC.generation4_typed A)(BC.generation4_typed B)(BC.generation4_typed k)
    (BC.generation4_typed d1)(BC.generation4_typed d2)).
Qed.

Theorem quote_contraction A B k d1 d2 :
  N.extract_native N.output_field (BC.quote(Raw.input A B k d1 d2))
    (BC.quote(Raw.output k d1 d2))(N.quote_frame A B k d1 d2) =ᵝ
  BC.quote(Raw.output k d1 d2).
Proof.
  exact(N.extract_constructor_beta N.output_field (BC.quote A)(BC.quote B)(BC.quote k)
    (BC.quote d1)(BC.quote d2)(BC.generation4 A)(BC.generation4 B)
    (BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2)).
Qed.
Theorem quote_expansion A B k d1 d2 :
  N.extract_native N.input_field (BC.quote(Raw.input A B k d1 d2))
    (BC.quote(Raw.output k d1 d2))(N.quote_frame A B k d1 d2) =ᵝ
  BC.quote(Raw.input A B k d1 d2).
Proof.
  exact(N.extract_constructor_beta N.input_field (BC.quote A)(BC.quote B)(BC.quote k)
    (BC.quote d1)(BC.quote d2)(BC.generation4 A)(BC.generation4 B)
    (BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2)).
Qed.

(** These alternatives cover EVERY raw tree, including malformed payloads
    and malformed wrappers. The constructor requires only independently
    constructed raw generation, never acceptance by a resource checker. *)
Theorem input_coverage c :
  Raw.split_input c=None \/
  exists A B k d1 d2,
    c=Raw.input A B k d1 d2 /\
    Typed ε (N.quote_frame A B k d1 d2)
      (Frame(BC.quote c)(BC.quote(Raw.output k d1 d2))) /\
    Raw.contract c=Some(Raw.output k d1 d2).
Proof.
  destruct(Raw.split_input c)as[[[[[A B]k]d1]d2]|]eqn:H.
  - right;apply Raw.split_input_exact in H;subst c.
    exists A,B,k,d1,d2;split;[reflexivity|];split.
    + exact(quote_frame_typed A B k d1 d2).
    + exact(Raw.contract_input A B k d1 d2).
  - left;reflexivity.
Qed.
Theorem output_coverage A B c :
  Raw.split_output c=None \/
  exists k d1 d2,
    c=Raw.output k d1 d2 /\
    Typed ε (N.quote_frame A B k d1 d2)
      (Frame(BC.quote(Raw.input A B k d1 d2))(BC.quote c)) /\
    Raw.expand A B c=Some(Raw.input A B k d1 d2).
Proof.
  destruct(Raw.split_output c)as[[[k d1]d2]|]eqn:H.
  - right;apply Raw.split_output_exact in H;subst c.
    exists k,d1,d2;split;[reflexivity|];split.
    + exact(quote_frame_typed A B k d1 d2).
    + exact(Raw.expand_output A B k d1 d2).
  - left;reflexivity.
Qed.
Theorem input_failure c : Raw.split_input c=None <->
  ~exists A B k d1 d2,c=Raw.input A B k d1 d2.
Proof.
  rewrite Raw.split_input_failure;split.
  - intros H [A[B[k[d1[d2 E]]]]];exact(H A B k d1 d2 E).
  - intros H A B k d1 d2 E;apply H;exists A,B,k,d1,d2;exact E.
Qed.
Theorem output_failure c : Raw.split_output c=None <->
  ~exists k d1 d2,c=Raw.output k d1 d2.
Proof.
  rewrite Raw.split_output_failure;split.
  - intros H [k[d1[d2 E]]];exact(H k d1 d2 E).
  - intros H k d1 d2 E;apply H;exists k,d1,d2;exact E.
Qed.
Theorem malformed_wrapper_rejected :
  Raw.split_input(Atom NZero)=None /\ Raw.split_output(Atom NZero)=None.
Proof. split;reflexivity. Qed.

End ResourceOccurrenceCoverage.
Print Assumptions ResourceOccurrenceCoverage.constructor_application.
Print Assumptions ResourceOccurrenceCoverage.quote_frame_typed.

Print Assumptions ResourceOccurrenceCoverage.quote_contraction.
Print Assumptions ResourceOccurrenceCoverage.quote_expansion.
Print Assumptions ResourceOccurrenceCoverage.input_coverage.
Print Assumptions ResourceOccurrenceCoverage.output_coverage.
Print Assumptions ResourceOccurrenceCoverage.input_failure.
Print Assumptions ResourceOccurrenceCoverage.output_failure.
