(** Arithmetic determinacy of an Atom payload transition.  Binary digits
    are recovered through the existing native width-one division graphs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeAdditionOrder EANativeMultiplication EANativeCodingAlgebra
  EANativeOrder EANativeFieldSemantics EANativeFields EAAckermannBits EAAckermannNumerals
  EAProofSyntaxAtoms EAProofNativeAtomsSmall EAProofNativeWordsBounds
  EAProofNativeAtomsValues EAProofNativeAtomsPrefixHelpers.
Import ListNotations.
Unset Implicit Arguments.

Definition eana_bit_term (bit : bool) := if bit then one else zero.
Definition eana_double_term (bit : bool) t := if bit then succ (add t t) else add t t.

Section AtomDigits.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_double_bit_evaluate rho tm m n bit : er_term_denote M rho tm m ->
  (er_term_denote M rho (eana_double_term bit tm) n <-> eana_double_bit M bit m n).
Proof.
  intro Hm. destruct bit; cbn [eana_double_term eana_double_bit].
  - change ((exists q, er_term_denote M rho (add tm tm) q /\ er_successor M q n) <->
      exists q, er_addition M m m q /\ er_successor M q n).
    setoid_rewrite (erv_binary M A rho 0 tm tm m m _ Hm Hm). reflexivity.
  - apply (erv_binary M A rho 0 tm tm m m n Hm Hm).
Qed.

Lemma eana_double_bit_prepend (bit : bool) m n o r : eaa_one M o ->
  eaa_index_value M (if bit then 1 else 0) r -> eana_double_bit M bit m n -> ean_prepend M m o r n.
Proof.
  intros Ho Hr Hbit. pose (rho := enc_values M [m;n]).
  assert (Hdigit : er_term_denote M rho (eana_bit_term bit) r).
  { destruct bit; exact (proj2 (eana_small_denote M rho _ r) Hr). }
  apply (proj1 (ean_prepend_denote M A rho (Var 0) one (eana_bit_term bit) (Var 1) m o r n
    ltac:(enc_eval A) (eaa_one_eval M rho o Ho) Hdigit ltac:(enc_eval A))).
  change (ent_equal M A rho (Var 1) (add (mul (exp2 one) (Var 0)) (eana_bit_term bit))).
  assert (E : ent_equal M A rho (Var 1) (eana_double_term bit (Var 0))).
  { apply (er_eq_same_value M A rho _ _ n); [enc_eval A|].
    exact (proj2 (eana_double_bit_evaluate rho (Var 0) m n bit ltac:(enc_eval A)) Hbit). }
  setoid_rewrite E. setoid_rewrite (eaa_exp_one M HM rho).
  setoid_rewrite (eaw_twice_exp M classic HM rho (Var 0)).
  destruct bit; cbn [eana_double_term eana_bit_term].
  - exact (ent_successor_as_add_one M HM rho (add (Var 0) (Var 0))).
  - setoid_rewrite (ent_add_zero M HM rho (add (Var 0) (Var 0))). reflexivity.
Qed.

Lemma eana_double_bit_split (bit : bool) m n o r : eaa_one M o ->
  eaa_index_value M (if bit then 1 else 0) r -> eana_double_bit M bit m n ->
  ean_shift M n o m /\ ean_low M n o r.
Proof.
  intros Ho Hr Hbit. apply (ean_prepend_split M classic HM m o r n);
    [|exact (eana_double_bit_prepend bit m n o r Ho Hr Hbit)].
  destruct bit; cbn in Hr.
  - apply (proj1 (enc_exp_fits_proper M A r r r o (er_eq_refl M A r)
      (eaa_one_unique M HM r o Hr Ho))), (eaa_one_fits M classic HM r Hr).
  - exact (ean_zero_fits M classic HM r o Hr).
Qed.

Theorem eana_double_bit_input_unique bit bit' m m' n :
  eana_double_bit M bit m n -> eana_double_bit M bit' m' n ->
  bit=bit' /\ er_equality M m m'.
Proof.
  intros H H'. destruct (er_zero_total M A) as [z Hz], (eaa_one_total M HM) as [o Ho].
  pose (r := if bit then o else z). pose (r' := if bit' then o else z).
  assert (Hr : eaa_index_value M (if bit then 1 else 0) r) by (destruct bit; assumption).
  assert (Hr' : eaa_index_value M (if bit' then 1 else 0) r') by (destruct bit'; assumption).
  destruct (eana_double_bit_split bit m n o r Ho Hr H) as [Hq Hlow],
    (eana_double_bit_split bit' m' n o r' Ho Hr' H') as [Hq' Hlow'].
  split; [|exact (ean_shift_unique M classic HM n o m m' Hq Hq')].
  pose proof (ean_low_unique M classic HM n o r r' Hlow Hlow') as E.
  destruct bit,bit'; try reflexivity; exfalso; apply (eaa_one_nonzero M classic HM o Ho).
  - exact (proj2 (er_zero_proper M A o z E) Hz).
  - exact (proj1 (er_zero_proper M A z o E) Hz).
Qed.

Lemma eana_step_ge_two n c m d two : eaa_index_value M 2 two ->
  eana_step M n c m d -> er_order M two n.
Proof.
  intros Htwo HS. pose proof HS as [o [Ho [Hom _]]].
  destruct (eana_step_bits M n c m d HS) as [bit [Hbit _]].
  pose (rho := enc_values M [m;n]).
  assert (Hone : ent_order M A rho one (Var 0)).
  { exact (proj2 (er_le_values M A rho one (Var 0) o m
      (proj2 (eana_small_denote M rho 1 o) Ho) ltac:(enc_eval A)) Hom). }
  assert (E : ent_equal M A rho (Var 1) (eana_double_term bit (Var 0))).
  { apply (er_eq_same_value M A rho _ _ n); [enc_eval A|].
    exact (proj2 (eana_double_bit_evaluate rho (Var 0) m n bit ltac:(enc_eval A)) Hbit). }
  apply (proj1 (er_le_values M A rho (eap_small 2) (Var 1) two n
    (proj2 (eana_small_denote M rho 2 two) Htwo) ltac:(enc_eval A))).
  change (ent_order M A rho (eap_small 2) (Var 1)). setoid_rewrite E.
  setoid_rewrite <- (eas_small_add M HM rho 1 1).
  apply (ent_order_transitive M classic HM rho (add one one)
    (add (Var 0) (Var 0)) (eana_double_term bit (Var 0))).
  - exact (ent_add_monotone M classic HM rho one one (Var 0) (Var 0) Hone Hone).
  - destruct bit; cbn [eana_double_term].
    + exact (ent_order_step M classic HM rho _ _ (ent_order_reflexive M classic HM rho _)).
    + exact (ent_order_reflexive M classic HM rho _).
Qed.

Theorem eana_step_not_small j n c m d : (j<2)%nat -> eaa_index_value M j n ->
  eana_step M n c m d -> False.
Proof.
  intros Hj Hn HS. destruct (eaa_index_value_total M HM 2) as [two Htwo].
  pose (rho := fun _ : nat => n).
  pose proof (proj2 (er_le_values M A rho (eap_small 2) (eap_small j) two n
    (proj2 (eana_small_denote M rho 2 two) Htwo) (proj2 (eana_small_denote M rho j n) Hn))
    (eana_step_ge_two n c m d two Htwo HS)) as H.
  apply (proj1 (eas_small_order M classic HM rho 2 j)) in H. lia.
Qed.

Theorem eana_positive_nonzero n c : eana_positive M n c -> ~er_zero M n.
Proof.
  intros (k & payload & codes & width & bound & sn & span & cap & Hk & HB & Hw & Hsn & Hspan & Hcap & HP & HC & HT) Hz.
  pose proof HT as (z & o & two & Hzero & Ho & Htwo & Hn & Hc & Hlast & Hend & Hedges).
  destruct (eana_trace_node M classic HM payload codes width bound k n c z n c HT
    (ean_zero_le M classic HM z k Hzero) Hn Hc) as [[Hone _]|(si & m & d & Hsi & Hsik & Hfm & Hfd & HS)].
  - exact (eaa_one_nonzero M classic HM n Hone Hz).
  - exact (eana_step_not_small 0 n c m d ltac:(lia) Hz HS).
Qed.

End AtomDigits.
Print Assumptions eana_double_bit_input_unique.
Print Assumptions eana_step_not_small.
Print Assumptions eana_positive_nonzero.
