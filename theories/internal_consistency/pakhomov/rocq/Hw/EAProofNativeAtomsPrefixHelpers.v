(** Fixed-prefix cancellation and local views of native Atom traces. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeFieldSemantics EANativeFields EANativeRecoding EANativeOrder
  EAAckermannNumerals EAProofSyntaxAtoms EAProofNativeSyntaxValues
  EAProofNativeSyntaxConcat EAProofNativeSyntaxPrefix EAProofNativeAtomsValues.
Import ListNotations.
Unset Implicit Arguments.

Definition eana_double_bit M (bit : bool) m n :=
  if bit then exists q, er_addition M m m q /\ er_successor M q n else er_addition M m m n.

Section AtomPrefixHelpers.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_index_proper k a b : er_equality M a b ->
  (eaa_index_value M k a <-> eaa_index_value M k b).
Proof.
  intro E. rewrite <- (eana_small_denote M (fun _ => a) k a),
    <- (eana_small_denote M (fun _ => a) k b).
  exact (er_term_output_proper M A (fun _ => a) (eap_small k) a b E).
Qed.
Lemma eana_step_proper n c m d n' c' m' d' :
  er_equality M n n' -> er_equality M c c' -> er_equality M m m' -> er_equality M d d' ->
  (eana_step M n c m d <-> eana_step M n' c' m' d').
Proof.
  intros En Ec Em Ed. rewrite <- (eana_step_denote M classic HM (enc_values M [n;c;m;d])
    (Var 0) (Var 1) (Var 2) (Var 3) n c m d ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eana_step_denote M classic HM (enc_values M [n';c';m';d'])
    (Var 0) (Var 1) (Var 2) (Var 3) n' c' m' d' ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|[|i]]]];
    assumption || apply er_eq_refl, A.
Qed.
Lemma eana_trace_node payload codes width bound k n c i x y :
  eana_trace M payload codes width bound k n c -> er_order M i k ->
  ean_field M payload width i x -> ean_field M codes width i y ->
  (eaa_index_value M 1 x /\ eaa_index_value M 2 y) \/
  exists si m d, er_successor M i si /\ er_order M si k /\
    ean_field M payload width si m /\ ean_field M codes width si d /\ eana_step M x y m d.
Proof.
  intros (z & o & t & Hz & Ho & Ht & Hhead & Hcode & Hlast & Hend & Hedges) Hik Hx Hy.
  destruct (er_unary_total M A 0 i) as [si Hsi].
  destruct (ean_order_discrete M classic HM i k si Hsi Hik) as [Eik|Hsik].
  - left. split.
    + apply (proj2 (eana_index_proper 1 x o
        (ean_field_unique M classic HM payload width k x o
          (enc_field_index M classic HM payload width i k x Eik Hx) Hlast))), Ho.
    + apply (proj2 (eana_index_proper 2 y t
        (ean_field_unique M classic HM codes width k y t
          (enc_field_index M classic HM codes width i k y Eik Hy) Hend))), Ht.
  - right. destruct (Hedges i si Hik Hsi Hsik)
      as (nn & cc & m & d & Hnn & Hcc & Hm & Hd & Hfn & Hfc & Hfm & Hfd & HS).
    exists si,m,d. repeat split; try assumption.
    apply (proj1 (eana_step_proper nn cc m d x y m d
      (ean_field_unique M classic HM payload width i nn x Hfn Hx)
      (ean_field_unique M classic HM codes width i cc y Hfc Hy)
      (er_eq_refl M A m) (er_eq_refl M A d))), HS.
Qed.

Lemma eana_prefix_proper bits b c b' c' : er_equality M b b' -> er_equality M c c' ->
  (eana_prefix M bits b c <-> eana_prefix M bits b' c').
Proof.
  intros Eb Ec. rewrite <- !(eana_prefix_denote M HM (fun _ => b)).
  exact (eas_prefix_proper M classic HM (fun _ => b) bits b c b' c' Eb Ec).
Qed.
Lemma eana_prefix_cons bit bits b c : eana_prefix M (bit::bits) b c <->
  exists d, eana_prefix M bits b d /\ eana_prefix M [bit] d c.
Proof.
  rewrite <- !(eana_prefix_denote M HM (fun _ => b)).
  setoid_rewrite <- (eana_prefix_denote M HM (fun _ => b)).
  exact (eas_prefix_cons M classic HM (fun _ => b) bit bits b c).
Qed.
Lemma eana_prefix_bit_unique bit bit' b c out :
  eana_prefix M [bit] b out -> eana_prefix M [bit'] c out -> bit=bit' /\ er_equality M b c.
Proof.
  rewrite <- !(eana_prefix_denote M HM (fun _ => b)).
  exact (eas_prefix_bit_unique M classic HM (fun _ => b) bit bit' b c out).
Qed.
Lemma eana_prefix_two_unique a b a' b' s t out :
  eana_prefix M [a;b] s out -> eana_prefix M [a';b'] t out ->
  a=a' /\ b=b' /\ er_equality M s t.
Proof.
  rewrite !(eana_prefix_cons _ [_]). intros [u [Hu Hpu]] [v [Hv Hpv]].
  destruct (eana_prefix_bit_unique a a' u v out Hpu Hpv) as [Ea Euv]. split; [exact Ea|].
  apply (eana_prefix_bit_unique b b' s t u Hu).
  exact (proj2 (eana_prefix_proper [b'] t u t v (er_eq_refl M A t) Euv) Hv).
Qed.
Lemma eana_prefix_false_true bit s t out :
  eana_prefix M [false] s out -> eana_prefix M [true;bit] t out -> False.
Proof.
  intros Hs Ht. apply eana_prefix_cons in Ht as [u [_ Hu]].
  destruct (eana_prefix_bit_unique false true s u out Hs Hu) as [E _]. discriminate.
Qed.
Lemma eana_prefix_append bits d c suffix out :
  eana_prefix M bits d c -> eas_concat_values M c suffix out ->
  exists r, eas_concat_values M d suffix r /\ eana_prefix M bits r out.
Proof.
  intros [a [Ha Hdc]] Hcout.
  destruct (eas_concat_associate M classic HM a d suffix c out Hdc Hcout) as [r [Hr Hout]].
  exists r. split; [exact Hr|]. exists a. auto.
Qed.
Lemma eana_step_bits n c m d : eana_step M n c m d ->
  exists bit, eana_double_bit M bit m n /\ eana_prefix M [true;bit] d c.
Proof.
  intros [o [Ho [Hom [[Hn Hp]|[q [Hq [Hqn Hp]]]]]]].
  - exists false. auto.
  - exists true. split; [exists q; auto|exact Hp].
Qed.
Lemma eana_double_bit_unique bit m n m' n' : er_equality M m m' ->
  eana_double_bit M bit m n -> eana_double_bit M bit m' n' -> er_equality M n n'.
Proof.
  intro Em. destruct bit; cbn [eana_double_bit].
  - intros [q [Hq Hqn]] [q' [Hq' Hq'n']].
    assert (Eq : er_equality M q q').
    { apply (er_binary_unique M A 0 m' m' q q'); [|exact Hq'].
      exact (proj1 (er_binary_proper M A 0 m m' m m' q q Em Em (er_eq_refl M A q)) Hq). }
    apply (er_unary_unique M A 0 q' n n'); [|exact Hq'n'].
    exact (proj1 (er_unary_proper M A 0 q q' n n Eq (er_eq_refl M A n)) Hqn).
  - intros H H'. apply (er_binary_unique M A 0 m' m' n n'); [|exact H'].
    exact (proj1 (er_binary_proper M A 0 m m' m m' n n Em Em (er_eq_refl M A n)) H).
Qed.

End AtomPrefixHelpers.
Print Assumptions eana_trace_node.
Print Assumptions eana_prefix_two_unique.
Print Assumptions eana_double_bit_unique.
