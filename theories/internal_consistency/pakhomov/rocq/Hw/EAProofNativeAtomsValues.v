(** Native semantics of the literal positive-payload and Atom tableaux.
    The trace positions and payloads range over an arbitrary original EA
    model.  The only external naturals below specify fixed finite prefixes. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EANativeOrder EANativeTermAlgebra EANativeRecoding EAAckermannNumerals
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns EAProofNativeAtomsSmall
  EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix.
Import ListNotations.
Unset Implicit Arguments.

Definition eana_prefix M bits suffix output := exists prefix,
  eaa_index_value M (N.to_nat (word_code bits)) prefix /\
  eas_concat_values M prefix suffix output.
Definition eana_step M n c m d := exists one,
  eaa_index_value M 1 one /\ er_order M one m /\
  ((er_addition M m m n /\ eana_prefix M [true;false] d c) \/
   (exists q, er_addition M m m q /\ er_successor M q n /\
     eana_prefix M [true;true] d c)).
Definition eana_edge M payload codes width bound i si := exists n c m d,
  er_order M n bound /\ er_order M c bound /\ er_order M m bound /\ er_order M d bound /\
  ean_field M payload width i n /\ ean_field M codes width i c /\
  ean_field M payload width si m /\ ean_field M codes width si d /\ eana_step M n c m d.
Definition eana_trace M payload codes width bound k n c := exists z one two,
  er_zero M z /\ eaa_index_value M 1 one /\ eaa_index_value M 2 two /\
  ean_field M payload width z n /\ ean_field M codes width z c /\
  ean_field M payload width k one /\ ean_field M codes width k two /\
  forall i si, er_order M i k -> er_successor M i si -> er_order M si k ->
    eana_edge M payload codes width bound i si.
Definition eana_positive M n c := exists k payload codes width bound sn span cap,
  er_order M k n /\ er_addition M n c bound /\ er_successor M bound width /\
  er_successor M n sn /\ er_multiplication M width sn span /\ er_exponent M span cap /\
  er_order M payload cap /\ er_order M codes cap /\
  eana_trace M payload codes width bound k n c.
Definition eana_atom M n c :=
  (er_zero M n /\ eaa_index_value M 4 c) \/
  exists d, er_order M d c /\ eana_positive M n d /\ eana_prefix M [false;true] d c.

Section NativeAtomsValues.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_small_denote rho k a :
  er_term_denote M rho (eap_small k) a <-> eaa_index_value M k a.
Proof.
  revert a. induction k; intro a; [reflexivity|].
  change ((exists b, er_term_denote M rho (eap_small k) b /\ er_successor M b a) <->
    exists b, eaa_index_value M k b /\ er_successor M b a).
  setoid_rewrite IHk. reflexivity.
Qed.
Lemma eana_literal_denote rho n a :
  er_term_denote M rho (eap_literal n) a <-> eaa_index_value M (N.to_nat n) a.
Proof.
  rewrite <- (eana_small_denote rho (N.to_nat n) a).
  exact (er_equal_term_evaluations M A rho _ _ (eas_literal_small M HM rho n) a).
Qed.
Lemma eana_index_unique k a b : eaa_index_value M k a -> eaa_index_value M k b ->
  er_equality M a b.
Proof.
  intros Ha Hb. apply (er_term_unique M A (fun _ => a) (eap_small k));
    apply eana_small_denote; assumption.
Qed.
Lemma eana_prefix_denote rho bits suffix output :
  eas_prefix M rho bits suffix output <-> eana_prefix M bits suffix output.
Proof. unfold eas_prefix, eana_prefix. setoid_rewrite eana_literal_denote. reflexivity. Qed.
Lemma eana_small_concat rho k tb tc b c :
  er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_concat_formula (eap_small k) tb tc) <->
    exists a, eaa_index_value M k a /\ eas_concat_values M a b c).
Proof.
  intros Hb Hc. destruct (er_term_total M A rho (eap_small k)) as [a Ha].
  rewrite (eas_concat_values_denote M classic HM rho (eap_small k) tb tc a b c Ha Hb Hc).
  split; [intro H; exists a; split; [exact (proj1 (eana_small_denote rho k a) Ha)|exact H]|].
  intros [a' [Ha' H]]. apply (proj1 (eas_concat_values_proper M classic HM a' b c a b c
    (eana_index_unique k a' a Ha' (proj1 (eana_small_denote rho k a) Ha))
    (er_eq_refl M A b) (er_eq_refl M A c))), H.
Qed.

Lemma eana_step_denote rho tn tc tm td n c m d :
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_term_denote M rho tm m -> er_term_denote M rho td d ->
  (er_formula_denote M rho (eap_pos_step_formula tn tc tm td) <-> eana_step M n c m d).
Proof.
  intros Hn Hc Hm Hd. destruct (er_term_total M A rho one) as [o Ho].
  unfold eap_pos_step_formula. rewrite !(er_and_denote M classic), (er_or_denote M classic),
    !(er_and_denote M classic), (er_le_values M A rho one tm o m Ho Hm),
    !(enc_eq_value M A rho tn _ n Hn),
    (erv_binary M A rho 0 tm tm m m n Hm Hm),
    (eana_small_concat rho 6 td tc d c Hd Hc), (eana_small_concat rho 7 td tc d c Hd Hc).
  assert (E : er_term_denote M rho (succ (add tm tm)) n <->
    exists q, er_addition M m m q /\ er_successor M q n).
  { change ((exists q, er_term_denote M rho (add tm tm) q /\ er_successor M q n) <->
      exists q, er_addition M m m q /\ er_successor M q n).
    setoid_rewrite (erv_binary M A rho 0 tm tm m m _ Hm Hm). reflexivity. }
  rewrite E. change ((er_order M o m /\
    ((er_addition M m m n /\ eana_prefix M [true;false] d c) \/
     ((exists q, er_addition M m m q /\ er_successor M q n) /\
       eana_prefix M [true;true] d c))) <-> eana_step M n c m d).
  assert (Hoi : eaa_index_value M 1 o) by (apply (proj1 (eana_small_denote rho 1 o)); exact Ho).
  unfold eana_step. split.
  - intros [Hom [H|[[q [Hq Hqn]] Hp]]]; exists o; repeat split; try assumption;
      [now left|right; exists q; auto].
  - intros [o' [Ho' [Hom [H|[q [Hq [Hqn Hp]]]]]]].
    + split; [|now left]. apply (proj1 (er_order_proper M A o' o m m
        (eana_index_unique 1 o' o Ho' Hoi) (er_eq_refl M A m))), Hom.
    + split; [|right; split; [now exists q|exact Hp]].
      apply (proj1 (er_order_proper M A o' o m m
        (eana_index_unique 1 o' o Ho' Hoi) (er_eq_refl M A m))), Hom.
Qed.


Lemma eana_exists4 rho tB p B : er_term_denote M rho tB B ->
  (er_formula_denote M rho
    (bounded_exists tB (bounded_exists (ren_term S tB)
      (bounded_exists (ren_term S (ren_term S tB))
        (bounded_exists (ren_term S (ren_term S (ren_term S tB))) p)))) <->
   exists n c m d, er_order M n B /\ er_order M c B /\ er_order M m B /\ er_order M d B /\
     er_formula_denote M (er_extend M d (er_extend M m (er_extend M c (er_extend M n rho)))) p).
Proof.
  intro HB.
  repeat (setoid_rewrite (enc_bounded_exists_denote M classic A _ _ _ B); [|enc_eval A]).
  split.
  - intros (n & Hn & c & Hc & m & Hm & d & Hd & H).
    exists n,c,m,d. tauto.
  - intros (n & c & m & d & Hn & Hc & Hm & Hd & H).
    exists n; split; [exact Hn |]. exists c; split; [exact Hc |].
    exists m; split; [exact Hm |]. exists d; tauto.
Qed.

Lemma eana_edge_denote rho tP tC tw tB ti payload codes width bound i si :
  er_term_denote M rho tP payload -> er_term_denote M rho tC codes ->
  er_term_denote M rho tw width -> er_term_denote M rho tB bound ->
  er_term_denote M rho ti i -> er_successor M i si ->
  (er_formula_denote M rho (eap_pos_trace_edge tP tC tw tB ti) <->
   eana_edge M payload codes width bound i si).
Proof.
  intros HP HC Hw HB Hi Hsi. unfold eap_pos_trace_edge. rewrite (eana_exists4 rho tB _ bound HB).
  assert (E : forall n c m d,
    er_formula_denote M (er_extend M d (er_extend M m (er_extend M c (er_extend M n rho))))
      (And (field_formula (eap_lift4 tP) (eap_lift4 tw) (eap_lift4 ti) (Var 3))
        (And (field_formula (eap_lift4 tC) (eap_lift4 tw) (eap_lift4 ti) (Var 2))
          (And (field_formula (eap_lift4 tP) (eap_lift4 tw) (succ (eap_lift4 ti)) (Var 1))
            (And (field_formula (eap_lift4 tC) (eap_lift4 tw) (succ (eap_lift4 ti)) (Var 0))
              (eap_pos_step_formula (Var 3) (Var 2) (Var 1) (Var 0)))))) <->
    ean_field M payload width i n /\ ean_field M codes width i c /\
    ean_field M payload width si m /\ ean_field M codes width si d /\ eana_step M n c m d).
  { intros n c m d. rewrite !(er_and_denote M classic).
    pose (tau := er_extend M d (er_extend M m (er_extend M c (er_extend M n rho)))).
    fold tau. rewrite (ean_field_denote M classic A tau (eap_lift4 tP) (eap_lift4 tw) (eap_lift4 ti)
      (Var 3) payload width i n ltac:(unfold tau,eap_lift4; enc_eval A)
      ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(enc_eval A)),
      (ean_field_denote M classic A tau (eap_lift4 tC) (eap_lift4 tw) (eap_lift4 ti)
      (Var 2) codes width i c ltac:(unfold tau,eap_lift4; enc_eval A)
      ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(enc_eval A)),
      (ean_field_denote M classic A tau (eap_lift4 tP) (eap_lift4 tw) (succ (eap_lift4 ti))
      (Var 1) payload width si m ltac:(unfold tau,eap_lift4; enc_eval A)
      ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(enc_eval A)),
      (ean_field_denote M classic A tau (eap_lift4 tC) (eap_lift4 tw) (succ (eap_lift4 ti))
      (Var 0) codes width si d ltac:(unfold tau,eap_lift4; enc_eval A)
      ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(unfold tau,eap_lift4; enc_eval A) ltac:(enc_eval A)),
      (eana_step_denote tau (Var 3) (Var 2) (Var 1) (Var 0) n c m d
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma eana_trace_denote rho tP tC tw tB tk tn tc payload codes width bound k n c :
  er_term_denote M rho tP payload -> er_term_denote M rho tC codes ->
  er_term_denote M rho tw width -> er_term_denote M rho tB bound ->
  er_term_denote M rho tk k -> er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_pos_trace_formula tP tC tw tB tk tn tc) <->
   eana_trace M payload codes width bound k n c).
Proof.
  intros HP HC Hw HB Hk Hn Hc. destruct (er_zero_total M A) as [z Hz],
    (er_term_total M A rho one) as [o Ho], (er_term_total M A rho (succ one)) as [t Ht].
  unfold eap_pos_trace_formula. rewrite !(er_and_denote M classic),
    (ean_field_denote M classic A rho tP tw zero tn payload width z n HP Hw Hz Hn),
    (ean_field_denote M classic A rho tC tw zero tc codes width z c HC Hw Hz Hc),
    (ean_field_denote M classic A rho tP tw tk one payload width k o HP Hw Hk Ho),
    (ean_field_denote M classic A rho tC tw tk (succ one) codes width k t HC Hw Hk Ht),
    (enc_bounded_forall_denote M A rho tk _ k Hk).
  assert (E : (forall i, er_order M i k ->
    er_formula_denote M (er_extend M i rho)
      (Imp (le (succ (Var 0)) (ren_term S tk))
        (eap_pos_trace_edge (ren_term S tP) (ren_term S tC)
          (ren_term S tw) (ren_term S tB) (Var 0)))) <->
    forall i si, er_order M i k -> er_successor M i si -> er_order M si k ->
      eana_edge M payload codes width bound i si).
  { split.
    - intros H i si Hik Hsi Hsik. apply (proj1 (eana_edge_denote (er_extend M i rho)
        (ren_term S tP) (ren_term S tC) (ren_term S tw) (ren_term S tB) (Var 0)
        payload codes width bound i si ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hsi)), (H i Hik).
      apply (proj2 (er_le_values M A (er_extend M i rho) (succ (Var 0)) (ren_term S tk) si k
        ltac:(enc_eval A) ltac:(enc_eval A))), Hsik.
    - intros H i Hik Hsik. destruct (er_unary_total M A 0 i) as [si Hsi].
      apply (proj2 (eana_edge_denote (er_extend M i rho)
        (ren_term S tP) (ren_term S tC) (ren_term S tw) (ren_term S tB) (Var 0)
        payload codes width bound i si ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hsi)), (H i si Hik Hsi).
      exact (proj1 (er_le_values M A (er_extend M i rho) (succ (Var 0)) (ren_term S tk) si k
        ltac:(enc_eval A) ltac:(enc_eval A)) Hsik). }
  rewrite E. unfold eana_trace. split.
  - intros (Hpn & Hcc & Hpo & Hct & Hedges). exists z,o,t.
    split; [exact Hz|]. split; [exact (proj1 (eana_small_denote rho 1 o) Ho)|].
    split; [exact (proj1 (eana_small_denote rho 2 t) Ht)|]. auto 6.
  - intros (zz & oo & tt & Hzz & Hoo & Htt & Hpn & Hcc & Hpo & Hct & Hedges).
    split; [exact (enc_field_index M classic HM payload width zz z n
      (er_zero_unique M A zz z Hzz Hz) Hpn)|].
    split; [exact (enc_field_index M classic HM codes width zz z c
      (er_zero_unique M A zz z Hzz Hz) Hcc)|].
    split.
    + apply (proj1 (ean_field_proper M classic A payload payload width width k k oo o
        (er_eq_refl M A payload) (er_eq_refl M A width) (er_eq_refl M A k)
        (eana_index_unique 1 oo o Hoo (proj1 (eana_small_denote rho 1 o) Ho)))), Hpo.
    + split; [|exact Hedges]. apply (proj1 (ean_field_proper M classic A codes codes width width k k tt t
        (er_eq_refl M A codes) (er_eq_refl M A width) (er_eq_refl M A k)
        (eana_index_unique 2 tt t Htt (proj1 (eana_small_denote rho 2 t) Ht)))), Hct.
Qed.


Lemma eana_positive_shape rho tn tc n c bound width sn span cap :
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_addition M n c bound -> er_successor M bound width -> er_successor M n sn ->
  er_multiplication M width sn span -> er_exponent M span cap ->
  (er_formula_denote M rho (eap_pos_bits_formula tn tc) <->
   exists k payload codes, er_order M k n /\ er_order M payload cap /\ er_order M codes cap /\
     eana_trace M payload codes width bound k n c).
Proof.
  intros Hn Hc HB Hw Hsn Hspan Hcap. unfold eap_pos_bits_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tn _ n Hn).
  assert (E : forall k, er_formula_denote M (er_extend M k rho)
    (bounded_exists (ren_term S (eap_pos_capacity tn tc))
      (bounded_exists (ren_term S (ren_term S (eap_pos_capacity tn tc)))
        (eap_pos_trace_formula (Var 1) (Var 0)
          (ren_term S (ren_term S (ren_term S (eap_pos_width tn tc))))
          (ren_term S (ren_term S (ren_term S (add tn tc)))) (Var 2)
          (ren_term S (ren_term S (ren_term S tn)))
          (ren_term S (ren_term S (ren_term S tc)))))) <->
    exists payload codes, er_order M payload cap /\ er_order M codes cap /\
      eana_trace M payload codes width bound k n c).
  { intro k. rewrite (enc_bounded_exists_denote M classic A (er_extend M k rho)
      (ren_term S (eap_pos_capacity tn tc)) _ cap ltac:(unfold eap_pos_capacity,eap_pos_width; enc_eval A)).
    assert (F : forall payload, er_formula_denote M (er_extend M payload (er_extend M k rho))
      (bounded_exists (ren_term S (ren_term S (eap_pos_capacity tn tc)))
        (eap_pos_trace_formula (Var 1) (Var 0)
          (ren_term S (ren_term S (ren_term S (eap_pos_width tn tc))))
          (ren_term S (ren_term S (ren_term S (add tn tc)))) (Var 2)
          (ren_term S (ren_term S (ren_term S tn)))
          (ren_term S (ren_term S (ren_term S tc))))) <->
      exists codes, er_order M codes cap /\ eana_trace M payload codes width bound k n c).
    { intro payload. rewrite (enc_bounded_exists_denote M classic A (er_extend M payload (er_extend M k rho))
        (ren_term S (ren_term S (eap_pos_capacity tn tc))) _ cap
        ltac:(unfold eap_pos_capacity,eap_pos_width; enc_eval A)).
      assert (G : forall codes, er_formula_denote M (er_extend M codes (er_extend M payload (er_extend M k rho)))
        (eap_pos_trace_formula (Var 1) (Var 0)
          (ren_term S (ren_term S (ren_term S (eap_pos_width tn tc))))
          (ren_term S (ren_term S (ren_term S (add tn tc)))) (Var 2)
          (ren_term S (ren_term S (ren_term S tn)))
          (ren_term S (ren_term S (ren_term S tc)))) <->
        eana_trace M payload codes width bound k n c).
      { intro codes. apply eana_trace_denote; unfold eap_pos_width; enc_eval A. }
      setoid_rewrite G. reflexivity. }
    setoid_rewrite F. split.
    - intros (payload & HP & codes & HC & H). exists payload,codes. auto.
    - intros (payload & codes & HP & HC & H). exists payload. split; [exact HP|]. exists codes. auto. }
  setoid_rewrite E. split.
  - intros (k & Hk & payload & codes & HP & HC & H). exists k,payload,codes. auto.
  - intros (k & payload & codes & Hk & HP & HC & H). exists k. split; [exact Hk|]. exists payload,codes. auto.
Qed.

Theorem eana_positive_denote rho tn tc n c :
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_pos_bits_formula tn tc) <-> eana_positive M n c).
Proof.
  intros Hn Hc. split.
  - intro H. destruct (er_binary_total M A 0 n c) as [bound HB],
      (er_unary_total M A 0 bound) as [width Hw], (er_unary_total M A 0 n) as [sn Hsn],
      (er_binary_total M A 1 width sn) as [span Hspan], (er_unary_total M A 1 span) as [cap Hcap].
    apply (proj1 (eana_positive_shape rho tn tc n c bound width sn span cap Hn Hc HB Hw Hsn Hspan Hcap)) in H.
    destruct H as (k & payload & codes & Hk & HP & HC & Htrace).
    exists k,payload,codes,width,bound,sn,span,cap. auto 9.
  - intros (k & payload & codes & width & bound & sn & span & cap &
      Hk & HB & Hw & Hsn & Hspan & Hcap & HP & HC & Htrace).
    apply (proj2 (eana_positive_shape rho tn tc n c bound width sn span cap Hn Hc HB Hw Hsn Hspan Hcap)).
    exists k,payload,codes. auto.
Qed.

Theorem eana_atom_denote rho tn tc n c :
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_atom_formula tn tc) <-> eana_atom M n c).
Proof.
  intros Hn Hc. unfold eap_atom_formula. rewrite (er_or_denote M classic), (er_and_denote M classic),
    (enc_eq_value M A rho tn zero n Hn), (enc_eq_value M A rho tc (eap_small 4) c Hc),
    (eana_small_denote rho 4 c), (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  assert (E : forall d, er_formula_denote M (er_extend M d rho)
    (And (eap_pos_bits_formula (ren_term S tn) (Var 0))
      (eap_concat_formula (eap_small 5) (Var 0) (ren_term S tc))) <->
    eana_positive M n d /\ eana_prefix M [false;true] d c).
  { intro d. rewrite (er_and_denote M classic),
      (eana_positive_denote (er_extend M d rho) (ren_term S tn) (Var 0) n d
        ltac:(enc_eval A) ltac:(enc_eval A)),
      (eana_small_concat (er_extend M d rho) 5 (Var 0) (ren_term S tc) d c
        ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eana_atom_proper n c n' c' : er_equality M n n' -> er_equality M c c' ->
  (eana_atom M n c <-> eana_atom M n' c').
Proof.
  intros En Ec. rewrite <- (eana_atom_denote (enc_values M [n;c]) (Var 0) (Var 1) n c
    ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eana_atom_denote (enc_values M [n';c']) (Var 0) (Var 1) n' c'
    ltac:(enc_eval A) ltac:(enc_eval A)).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|i]];
    assumption || apply er_eq_refl, A.
Qed.

End NativeAtomsValues.
Print Assumptions eana_small_denote.
Print Assumptions eana_step_denote.
Print Assumptions eana_edge_denote.
Print Assumptions eana_trace_denote.
Print Assumptions eana_positive_denote.
Print Assumptions eana_atom_denote.
Print Assumptions eana_atom_proper.
