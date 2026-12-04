(** A quantifier update keeps a fixed number of low fields.  It is total
    even when all assignment slots are occupied, and preserves exactly
    the live shifted fields. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativePredecessor EANativeTermOrder EANativeCodingAlgebra
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecoding EANativeTower
  EACodedSatisfactionAssignments EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

Section Truncation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_below_slots_index k slots i : er_successor M k slots ->
  ~er_order M slots i -> er_order M i k.
Proof.
  intros Hks Hi. destruct (ean_order_total M classic HM i k) as [H|H]; [exact H|].
  destruct (ean_order_discrete M classic HM k i slots Hks H) as [E|Hbad]; [|contradiction].
  exact (proj1 (er_order_proper M A k i k k E (er_eq_refl M A k))
    (ean_order_reflexive M classic HM k)).
Qed.

Lemma ecs_exponent_input_order a b ea eb : er_exponent M a ea -> er_exponent M b eb ->
  (er_order M ea eb <-> er_order M a b).
Proof.
  intros Ha Hb. pose (rho := enc_values M [a;b]).
  pose proof (ent_exp_order M classic HM rho (Var 0) (Var 1)) as H.
  unfold ent_order in H.
  rewrite (er_le_values M A rho (exp2 (Var 0)) (exp2 (Var 1)) ea eb
    ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 0) (Var 1) a b ltac:(enc_eval A) ltac:(enc_eval A)) in H.
  exact H.
Qed.

Theorem ecs_capacity_index_unique D capacity k l : ~er_zero M D ->
  ecs_capacity M D k capacity -> ecs_capacity M D l capacity -> er_equality M k l.
Proof.
  intros HD [sk [p [Hsk [Hp Hep]]]] [sl [q [Hsl [Hq Heq]]]].
  assert (Epq : er_equality M p q).
  { apply (ean_order_antisymmetric M classic HM p q).
    - exact (proj1 (ecs_exponent_input_order p q capacity capacity Hep Heq)
        (ean_order_reflexive M classic HM capacity)).
    - exact (proj1 (ecs_exponent_input_order q p capacity capacity Heq Hep)
        (ean_order_reflexive M classic HM capacity)). }
  assert (Esk : er_equality M sk sl).
  { apply (ean_order_antisymmetric M classic HM sk sl).
    - apply (proj1 (ean_mul_order_right M classic HM sk sl D p q HD
        (enf_mul_comm M classic HM D sk p Hp) (enf_mul_comm M classic HM D sl q Hq))).
      exact (proj1 (er_order_proper M A p p p q (er_eq_refl M A p) Epq)
        (ean_order_reflexive M classic HM p)).
    - apply (proj1 (ean_mul_order_right M classic HM sl sk D q p HD
        (enf_mul_comm M classic HM D sl q Hq) (enf_mul_comm M classic HM D sk p Hp))).
      exact (proj1 (er_order_proper M A p q p p Epq (er_eq_refl M A p))
        (ean_order_reflexive M classic HM p)). }
  exact (erb_successor_injective M (ean_model_base_laws M classic HM) k l sk sl Hsk Hsl Esk).
Qed.

Lemma ecs_capacity_index_bound D k capacity : ~er_zero M D ->
  ecs_capacity M D k capacity -> er_order M k capacity.
Proof.
  intros HD [slots [length [Hs [Hl He]]]].
  exact (ean_order_transitive M classic HM k slots capacity
    (ean_successor_le M classic HM k slots Hs)
    (ean_order_transitive M classic HM slots length capacity
      (ean_mul_self_lower M classic HM slots D length HD (enf_mul_comm M classic HM D slots length Hl))
      (ent_exponent_index_le M classic HM length capacity He))).
Qed.

Lemma ecs_recoded_same_width c D b k i v : enc_recoded M c D b D k -> er_order M i k ->
  (ean_field M b D i v <-> ean_field M c D i v).
Proof.
  intros Hrec Hi. split.
  - intro Hv. destruct (ean_field_total M classic HM c D i) as [u [_ Hu]].
    pose proof (enc_same_at M classic HM c D b D k i u (proj2 Hrec) Hi Hu) as Hb.
    exact (enc_field_output M classic HM c D i u v
      (ean_field_unique M classic HM b D i u v Hb Hv) Hu).
  - exact (enc_same_at M classic HM c D b D k i v (proj2 Hrec) Hi).
Qed.

Lemma ecs_value_width_nonzero x D : ~er_order M D x -> ~er_zero M D.
Proof. intros Hx HD. exact (Hx (ean_zero_le M classic HM D x HD)). Qed.

Theorem ecs_truncated_push_total a D capacity x k :
  ecs_capacity M D k capacity -> ~er_order M D x ->
  exists b, ~er_order M capacity b /\ ecs_truncated_push M a D capacity x b.
Proof.
  intros Hcap Hx. destruct (ean_prepend_total M HM a D x) as [raw Hraw].
  destruct (enc_recode_total M classic HM raw D D k
    ltac:(intros i Hi r Hr Hfield; exact (ean_field_fits M HM raw D i r Hfield))) as [b Hb].
  exists b. split.
  - destruct Hcap as [slots [length [Hs [Hl He]]]].
    apply (proj1 (ean_sequence_bound_capacity M HM b D slots length capacity Hl He)).
    exact (enc_recoded_length_bound M A raw D b D k slots Hs Hb).
  - exists k. split; [exact (ecs_capacity_index_bound D k capacity (ecs_value_width_nonzero x D Hx) Hcap)|].
    split; [exact Hcap|]. now exists raw.
Qed.

Lemma ecs_truncated_push_recoded a D capacity x b k :
  ecs_capacity M D k capacity -> ~er_order M D x -> ecs_truncated_push M a D capacity x b ->
  exists raw, ean_prepend M a D x raw /\ enc_recoded M raw D b D k.
Proof.
  intros Hcap Hx [l [_ [Hcap' [raw [Hraw [Hbound Hsame]]]]]].
  pose proof (ecs_capacity_index_unique D capacity l k (ecs_value_width_nonzero x D Hx) Hcap' Hcap) as E.
  exists raw. split; [exact Hraw|]. split.
  - destruct Hbound as [sl [Hsl Hb]]. exists sl. split; [|exact Hb].
    exact (proj1 (er_unary_proper M A 0 l k sl sl E (er_eq_refl M A sl)) Hsl).
  - intros i Hi r Hr Hfield. apply (Hsame i); [|exact Hr|exact Hfield].
    exact (proj2 (er_order_proper M A i i l k (er_eq_refl M A i) E) Hi).
Qed.

Theorem ecs_truncated_push_first a D capacity x b z : er_zero M z -> ~er_order M D x ->
  ecs_truncated_push M a D capacity x b -> ean_field M b D z x.
Proof.
  intros Hz Hx [k [_ [_ [raw [Hraw Hrec]]]]].
  apply (enc_same_at M classic HM raw D b D k z x (proj2 Hrec)
    (ean_zero_le M classic HM z k Hz)).
  exact (ean_prepend_first M classic HM a D x raw z Hz (ecs_value_fits M classic HM x D Hx) Hraw).
Qed.

Theorem ecs_truncated_push_access a D capacity x b k slots i si v :
  er_successor M k slots -> ecs_capacity M D k capacity -> er_successor M i si ->
  ~er_order M slots si -> ~er_order M D x -> ecs_truncated_push M a D capacity x b ->
  (ean_field M b D si v <-> ean_field M a D i v).
Proof.
  intros Hslots Hcap Hi Hsi Hx Hpush.
  destruct (ecs_truncated_push_recoded a D capacity x b k Hcap Hx Hpush) as [raw [Hraw Hrec]].
  rewrite (ecs_recoded_same_width raw D b k si v Hrec (ecs_below_slots_index k slots si Hslots Hsi)).
  exact (ecs_push_access M classic HM a D x raw i si v Hx Hi Hraw).
Qed.

Theorem ecs_truncated_push_assignment a D capacity x b k slots :
  er_successor M k slots -> ecs_capacity M D k capacity -> ecs_assignment M a D slots ->
  ~er_order M D x -> ecs_truncated_push M a D capacity x b -> ecs_assignment M b D slots.
Proof.
  intros Hslots Hcap Ha Hx Hpush.
  destruct (ecs_truncated_push_recoded a D capacity x b k Hcap Hx Hpush) as [raw [Hraw Hrec]].
  split; [exact (enc_recoded_length_bound M A raw D b D k slots Hslots Hrec)|].
  destruct (er_unary_total M A 0 slots) as [ss Hss].
  pose proof (ecs_push_assignment M classic HM a D slots ss x raw Hss Ha Hx Hraw) as Hassignment.
  intros i Hi. assert (Hiss : ~er_order M ss i).
  { intro H. apply Hi. exact (ean_order_transitive M classic HM slots ss i
      (ean_successor_le M classic HM slots ss Hss) H). }
  destruct (ecs_assignment_access M raw D ss i Hassignment Hiss) as [v [Hv Hfield]].
  exists v. split; [exact Hv|].
  exact (proj2 (ecs_recoded_same_width raw D b k i v Hrec
    (ecs_below_slots_index k slots i Hslots Hi)) Hfield).
Qed.

Theorem ecs_quantifier_assignment_total a D capacity x k slots :
  er_successor M k slots -> ecs_capacity M D k capacity -> ecs_assignment M a D slots ->
  ~er_order M D x -> exists b, ~er_order M capacity b /\ ecs_assignment M b D slots /\
    ecs_truncated_push M a D capacity x b.
Proof.
  intros Hslots Hcap Ha Hx. destruct (ecs_truncated_push_total a D capacity x k Hcap Hx) as [b [Hb Hpush]].
  exists b. split; [exact Hb|]. split; [|exact Hpush].
  exact (ecs_truncated_push_assignment a D capacity x b k slots Hslots Hcap Ha Hx Hpush).
Qed.

End Truncation.

Print Assumptions ecs_capacity_index_unique.
Print Assumptions ecs_truncated_push_total.
Print Assumptions ecs_truncated_push_first.
Print Assumptions ecs_truncated_push_access.
Print Assumptions ecs_quantifier_assignment_total.
