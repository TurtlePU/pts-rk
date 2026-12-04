(** Functionality and bounds of the actual fixed-capacity assignment update. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecodingUniqueness
  EACodedSatisfactionAssignments EACodedSatisfactionTruncationSyntax
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation.
Import ListNotations.
Unset Implicit Arguments.

Section Laws.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_recoded_source_transport c c' w d v n : er_equality M c c' ->
  enc_recoded M c w d v n -> enc_recoded M c' w d v n.
Proof.
  intros E [Hbound Hsame]. split; [exact Hbound|]. intros i Hi r Hr Hfield.
  apply (Hsame i Hi r).
  - exact (proj2 (er_order_proper M A r r c c' (er_eq_refl M A r) E) Hr).
  - exact (proj2 (ean_field_proper M classic A c c' w w i i r r E
      (er_eq_refl M A w) (er_eq_refl M A i) (er_eq_refl M A r)) Hfield).
Qed.

Theorem ecs_truncated_push_unique a D capacity x b b' : ~er_order M D x ->
  ecs_truncated_push M a D capacity x b -> ecs_truncated_push M a D capacity x b' -> er_equality M b b'.
Proof.
  intros Hx [k [Hk [Hcap [raw [Hraw Hrec]]]]] Hpush'.
  destruct (ecs_truncated_push_recoded M classic HM a D capacity x b' k Hcap Hx Hpush') as [raw' [Hraw' Hrec']].
  apply (enc_recoded_output_unique M classic HM raw' D b b' D k); [|exact Hrec'].
  exact (ecs_recoded_source_transport raw raw' D b D k
    (ecs_push_unique M HM a D x raw raw' Hraw Hraw') Hrec).
Qed.

Theorem ecs_truncated_push_bound a D capacity x b k : ecs_capacity M D k capacity ->
  ~er_order M D x -> ecs_truncated_push M a D capacity x b -> ~er_order M capacity b.
Proof.
  intros Hcap Hx Hpush.
  destruct (ecs_truncated_push_recoded M classic HM a D capacity x b k Hcap Hx Hpush) as [raw [Hraw Hrec]].
  destruct Hcap as [slots [length [Hs [Hl He]]]].
  apply (proj1 (ean_sequence_bound_capacity M HM b D slots length capacity Hl He)).
  exact (enc_recoded_length_bound M A raw D b D k slots Hs Hrec).
Qed.

Theorem ecs_truncated_push_proper a a' D capacity x x' b b' :
  er_equality M a a' -> er_equality M x x' -> er_equality M b b' ->
  (ecs_truncated_push M a D capacity x b <-> ecs_truncated_push M a' D capacity x' b').
Proof.
  intros Ea Ex Eb. pose (rho := enc_values M [a;D;capacity;x;b]).
  pose (tau := enc_values M [a';D;capacity;x';b']).
  rewrite <- (ecs_truncated_push_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)
    a D capacity x b ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ecs_truncated_push_denote M classic HM tau (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)
    a' D capacity x' b' ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|[|j]]]]]; cbn [rho tau enc_values nth]; assumption || apply er_eq_refl, A.
Qed.

End Laws.
Print Assumptions ecs_truncated_push_unique.
Print Assumptions ecs_truncated_push_bound.
Print Assumptions ecs_truncated_push_proper.
