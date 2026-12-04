(** Typed-target views of raw term transformations.  All transforms retain
    non-variable constructor symbols, so foreign output branches cannot be
    mistaken for H terms. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeSyntaxViews EAProofNativeSyntaxParsing EAProofNativeContextPatterns
  EAProofNativeTransformValues EAProofNativeTransformTerm EAProofNativeTransformRaw EAProofNativeTransformTermViews.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_h_inverse_row M R r d table C x y :=
  (exists n, eas_var_graph M n x /\ eant_variable M R r d n y) \/
  exists a b, er_order M a C /\ er_order M b C /\ ~er_order M y b /\
    eas_h_typed M true b /\ eas_unary_graph M eap_vh_pattern a x /\
    eas_unary_graph M eap_vh_pattern b y /\ eant_selected2 M table C a b.

Section InverseViews.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_typed_inverse_step R r d table C x y : eas_h_typed M true y ->
  eant_term_step M R r d table C x y -> eant_h_inverse_row M R r d table C x y.
Proof.
  intros Htyped [Hvar|[Hconst|[Hfn1|Hfn2]]].
  - destruct Hvar as (n & Hn & Hsource & HR). left. exists n. split; [|exact HR].
    exact (proj1 (eant_var_value M classic HM (er_default M) (er_default M) n x) Hsource).
  - destruct Hconst as (f & Hf & Hsource & E).
    pose proof (proj1 (eas_h_typed_proper M HM true y x E) Htyped) as Hx.
    destruct (eas_h_term_view M classic HM x Hx) as [[n [_ Hvar]]|[a [Hxa [Ha Hvh]]]]; exfalso.
    + pose proof (eant_heads_same_code M classic HM (Atom 0) (Atom 1) x
        (eas_variable_head M classic HM n x Hvar) (eant_fn0_head M classic HM f x Hsource)) as Etag. discriminate Etag.
    + pose proof (eant_heads_same_code M classic HM (Atom 2) (Atom 1) x
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hvh) (eant_fn0_head M classic HM f x Hsource)) as Etag. discriminate Etag.
  - destruct Hfn1 as (f & a & b & Hf & Ha & Hb & Hsource & Htarget & Hsel).
    destruct (eas_h_term_view M classic HM y Htyped) as [[n [_ Hvar]]|[u [Hyu [Hu Hvh]]]].
    + pose proof Htarget as Hhead. apply (eant_fn1_shape M classic HM) in Hhead as (atom & tail & Htail & _).
      exfalso. pose proof (eant_heads_same_code M classic HM (Atom 0) (Atom 2) y
        (eas_variable_head M classic HM n y Hvar) ltac:(now exists tail)) as Etag. discriminate Etag.
    + destruct (er_zero_total M A) as [z Hz].
      destruct (eant_fn1_injective M classic HM z f u b y (eant_vh_raw M classic HM z u y Hz Hvh) Htarget) as [Ezf Eub].
      assert (Hfz : er_zero M f) by (exact (proj1 (er_zero_proper M A z f Ezf) Hz)).
      pose proof (eant_fn1_zero_vh M classic HM f b y Hfz Htarget) as Hbvh.
      right. exists a,b. split; [exact Ha|]. split; [exact Hb|]. split.
      * eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeRight, EAWCodeHere|exact Hbvh].
      * split; [exact (proj1 (eas_h_typed_proper M HM true u b Eub) Hu)|].
        split; [exact (eant_fn1_zero_vh M classic HM f a x Hfz Hsource)|]. auto.
  - destruct Hfn2 as (f & a & b & u & v & Hf & Ha & Hb & Hu & Hv & Hsource & Htarget & Hsel & Hsel').
    destruct (eas_h_term_view M classic HM y Htyped) as [[n [_ Hvar]]|[a' [Hya' [Ha' Hvh]]]]; exfalso.
    + pose proof (eant_heads_same_code M classic HM (Atom 0) (Atom 3) y
        (eas_variable_head M classic HM n y Hvar) (eant_fn2_head M classic HM f b v y Htarget)) as Etag. discriminate Etag.
    + pose proof (eant_heads_same_code M classic HM (Atom 2) (Atom 3) y
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a' y Hvh) (eant_fn2_head M classic HM f b v y Htarget)) as Etag. discriminate Etag.
Qed.

End InverseViews.
Print Assumptions eant_typed_inverse_step.
