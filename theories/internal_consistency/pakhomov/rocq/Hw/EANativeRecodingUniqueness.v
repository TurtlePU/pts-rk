(** Extensionality of bounded packed sequences, and output functionality
    of the existing native recoder.  Widths and lengths may be nonstandard. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeModelLaws EANativeInduction EANativeOrder EANativeAddition
  EANativeCodingSyntax EANativeCodingAlgebra EANativeTermAlgebra EANativeTermOrder EANativeEvalTactics
  EANativeFieldSemantics EANativeFields EANativeRecodingSemantics EANativeRecoding
  EAAckermannBits EANativeRecodingUniquenessSyntax.
Import ListNotations.
Unset Implicit Arguments.

Section Uniqueness.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Lemma enr_sequence_single_fits c w z o : er_zero M z -> er_successor M z o ->
  ean_sequence_bound M c w o -> enc_exp_fits M c w.
Proof.
  intros Hz Ho H. pose (rho := enc_values M [c;w]).
  pose proof (proj2 (ean_sequence_bound_denote M A rho (Var 0) (Var 1) one c w o
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) H) as Hfit.
  change (~ent_order M A rho (exp2 (mul (Var 1) one)) (Var 0)) in Hfit.
  setoid_rewrite (ent_mul_one M classic HM rho (Var 1)) in Hfit.
  exact (proj1 (enc_exp_fits_denote M A rho (Var 0) (Var 1) c w ltac:(enc_eval A) ltac:(enc_eval A)) Hfit).
Qed.

Lemma enr_sequence_shift c w q n sn : er_successor M n sn -> ean_shift M c w q ->
  ean_sequence_bound M c w sn -> ean_sequence_bound M q w n.
Proof.
  intros Hsn Hq Hb. destruct (er_binary_total M A 1 w n) as [k Hk],
    (er_binary_total M A 1 w sn) as [sk Hsk].
  assert (Hadd : er_addition M w k sk).
  { apply (ean_add_commutative M classic HM k w sk).
    exact (proj1 (er_mul_successor_iff M A B w n sn k sk Hsn Hk) Hsk). }
  apply (proj2 (ean_sequence_bound_fits M HM q w n k Hk)).
  exact (ean_shift_fit M classic HM c w q k sk Hadd Hq
    (proj1 (ean_sequence_bound_fits M HM c w sn sk Hsk) Hb)).
Qed.

Lemma enr_same_shift a b w qa qb n sn : er_successor M n sn ->
  ean_shift M a w qa -> ean_shift M b w qb -> enc_same M a w b w sn -> enc_same M qa w qb w n.
Proof.
  intros Hsn Hqa Hqb Hsame i Hi r _ Hr. destruct (er_unary_total M A 0 i) as [si Hsi].
  apply (proj2 (ean_shift_field_iff M classic HM b w qb i si r Hsi Hqb)).
  apply (enc_same_at M classic HM a w b w sn si r Hsame).
  - exact (proj1 (ean_successor_order M classic HM i n si sn Hsi Hsn) Hi).
  - exact (ean_shift_field M classic HM a w qa i si r Hsi Hqa Hr).
Qed.

Lemma enr_self_recoded c w n sn : er_successor M n sn -> ean_sequence_bound M c w sn ->
  enc_recoded M c w c w n.
Proof. intros Hsn Hb. split; [exists sn; auto|]. intros i Hi r Hr Hfield. exact Hfield. Qed.

Lemma enr_unique_zero C w z : er_zero M z -> enr_unique_property M C w z.
Proof.
  intros Hz a b Ha Hb Hself Hrec. destruct (er_unary_total M A 0 z) as [o Ho].
  pose proof (enr_sequence_single_fits a w z o Hz Ho
    (enc_recoded_length_bound M A a w a w z o Ho Hself)) as Hafit.
  pose proof (enr_sequence_single_fits b w z o Hz Ho
    (enc_recoded_length_bound M A a w b w z o Ho Hrec)) as Hbfit.
  apply (ean_field_unique M classic HM b w z a b).
  - apply (enc_same_at M classic HM a w b w z z a (proj2 Hrec) (ean_order_reflexive M classic HM z)).
    exact (ean_field_small M classic HM a w z Hz Hafit).
  - exact (ean_field_small M classic HM b w z Hz Hbfit).
Qed.

Lemma enr_unique_step C w n sn : er_successor M n sn ->
  enr_unique_property M C w n -> enr_unique_property M C w sn.
Proof.
  intros Hsn IH a b Ha Hb Hself Hrec. destruct (er_unary_total M A 0 sn) as [ssn Hssn].
  destruct (ean_shift_total M classic HM a w) as [qa [Hqa_bound Hqa]],
    (ean_shift_total M classic HM b w) as [qb [Hqb_bound Hqb]].
  assert (Hqa_fit : ean_sequence_bound M qa w sn).
  { exact (enr_sequence_shift a w qa sn ssn Hssn Hqa
      (enc_recoded_length_bound M A a w a w sn ssn Hssn Hself)). }
  assert (Hqb_fit : ean_sequence_bound M qb w sn).
  { exact (enr_sequence_shift b w qb sn ssn Hssn Hqb
      (enc_recoded_length_bound M A a w b w sn ssn Hssn Hrec)). }
  assert (Etails : er_equality M qa qb).
  { apply (IH qa qb (ean_order_transitive M classic HM qa a C Hqa_bound Ha)
      (ean_order_transitive M classic HM qb b C Hqb_bound Hb) (enr_self_recoded qa w n sn Hsn Hqa_fit)).
    split; [exists sn; auto|]. exact (enr_same_shift a b w qa qb n sn Hsn Hqa Hqb (proj2 Hrec)). }
  destruct (er_zero_total M A) as [z Hz].
  destruct (ean_field_total M classic HM a w z) as [r [_ Hr]],
    (ean_field_total M classic HM b w z) as [s [_ Hs]].
  apply (eaa_prepend_unique M HM qa qb w r s a b Etails).
  - apply (ean_field_unique M classic HM b w z r s); [|exact Hs].
    exact (enc_same_at M classic HM a w b w sn z r (proj2 Hrec) (ean_zero_le M classic HM z sn Hz) Hr).
  - exact (ean_field_decomposition M classic HM a w qa z r Hz Hqa Hr).
  - exact (ean_field_decomposition M classic HM b w qb z s Hz Hqb Hs).
Qed.

Theorem enr_bounded_sequence_extensional C w n : enr_unique_property M C w n.
Proof.
  apply (ean_definable_induction M classic HM (enr_unique_property M C w)
    (enr_unique_definable M classic HM C w) (enr_unique_zero C w) (enr_unique_step C w)).
Qed.

Theorem enc_recoded_output_unique c w d e v n :
  enc_recoded M c w d v n -> enc_recoded M c w e v n -> er_equality M d e.
Proof.
  intros Hd He.
  assert (Hself : enc_recoded M d v d v n).
  { split; [exact (proj1 Hd)|]. intros i Hi r Hr Hfield. exact Hfield. }
  assert (Hde : enc_recoded M d v e v n).
  { split; [exact (proj1 He)|]. intros i Hi r Hr Hfield.
    destruct (ean_field_total M classic HM c w i) as [s [_ Hs]].
    pose proof (enc_same_at M classic HM c w d v n i s (proj2 Hd) Hi Hs) as Hds.
    exact (enc_field_output M classic HM e v i s r (ean_field_unique M classic HM d v i s r Hds Hfield)
      (enc_same_at M classic HM c w e v n i s (proj2 He) Hi Hs)). }
  destruct (ean_order_total M classic HM d e) as [H|H].
  - exact (enr_bounded_sequence_extensional e v n d e H (ean_order_reflexive M classic HM e) Hself Hde).
  - exact (enr_bounded_sequence_extensional d v n d e (ean_order_reflexive M classic HM d) H Hself Hde).
Qed.

End Uniqueness.
Print Assumptions enr_bounded_sequence_extensional.
Print Assumptions enc_recoded_output_unique.
