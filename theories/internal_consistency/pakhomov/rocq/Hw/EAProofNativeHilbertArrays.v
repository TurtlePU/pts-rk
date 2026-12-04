(** Soundness of the actual numerical proof-array predicate in arbitrary EA
    models.  A bounded-definable claim property and the three literal local
    rule laws suffice, even when the code and line count are nonstandard. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction EANativeOrder EANativeCodingSyntax EANativeFieldSemantics
  EANativeFields EAProofPredicateHilbertSyntax EAProofPredicateHilbertBindings
  EAProofPredicateHilbertRules EAProofPredicateHilbertArraySyntax
  EAProofNativeHilbertBindings EAProofNativeHilbertRules EAProofNativeHilbertInduction.
Unset Implicit Arguments.

Section Arrays.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (cap : er_carrier M) (P : er_carrier M -> Prop)
  (ax : term -> term -> formula) (HD : ean_bounded_definable M P)
  (HL : ehn_rule_laws M cap P ax).
Let A := er_model_algebra M HM.

Lemma ehn_row_sound rho tcap tL tA tR tw ti claims w i c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tw w -> er_term_denote M rho ti i ->
  (forall j a, ~er_order M i j -> er_order M a cap -> ean_field M claims w j a -> P a) ->
  er_formula_denote M rho (eph_row_formula ax tcap tL tA tR tw ti) ->
  ean_field M claims w i c -> P c.
Proof.
  intros Hcap Hclaims Hw Hi IH H F. unfold eph_row_formula in H.
  apply (proj1 (ehn_exists_denote M classic A 4 rho tcap cap _ Hcap)) in H.
  cbn [ehn_witnesses] in H. destruct H as (s & Hs & t & Ht & a & Ha & r & Hr & H).
  pose (tau := er_extend M r (er_extend M a (er_extend M t (er_extend M s rho)))).
  fold tau in H. unfold eph_row_matrix in H. repeat rewrite (er_and_denote M classic) in H.
  destruct H as [_ [_ [Fa [_ [_ [_ Hrule]]]]]].
  apply (proj1 (ean_field_denote M classic A tau (eph_lift 4 tA) (eph_lift 4 tw)
    (eph_lift 4 ti) (Var 1) claims w i a ltac:(unfold tau; ehn_eval A)
    ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A))) in Fa.
  apply (proj1 (ehn_definable_proper M HM P HD a c
    (ean_field_unique M classic HM claims w i a c Fa F))).
  exact (ehn_rule_sound M classic HM cap P ax HL tau (eph_lift 4 tcap)
    (eph_lift 4 tA) (eph_lift 4 tw) (eph_lift 4 ti) (Var 1) (Var 0) claims w i a
    ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A)
    ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A)
    ltac:(unfold tau; ehn_eval A) Ha IH Hrule).
Qed.

Lemma ehn_rows_at rho tcap tL tA tR tw tn n i :
  er_term_denote M rho tn n -> ~er_order M n i ->
  er_formula_denote M rho (eph_rows_formula ax tcap tL tA tR tw tn) ->
  er_formula_denote M (er_extend M i rho)
    (eph_row_formula ax (ren_term S tcap) (ren_term S tL) (ren_term S tA)
      (ren_term S tR) (ren_term S tw) (Var 0)).
Proof.
  intros Hn Hi H. unfold eph_rows_formula in H.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn) in H.
  assert (Hin : er_order M i n) by (destruct (ean_order_total M classic HM i n); tauto).
  specialize (H i Hin). apply H. destruct (er_unary_total M A 0 i) as [si Esi].
  apply (proj2 (er_le_values M A (er_extend M i rho) (succ (Var 0)) (ren_term S tn)
    si n ltac:(ehn_eval A) ltac:(ehn_eval A))).
  destruct (ean_order_discrete M classic HM i n si Esi Hin) as [E|Hsi]; [|exact Hsi].
  exfalso. apply Hi. exact (proj2 (er_order_proper M A n n i n (er_eq_refl M A n) E)
    (ean_order_reflexive M classic HM n)).
Qed.

Lemma ehn_strict_nested n i j : ~er_order M n i -> ~er_order M i j -> ~er_order M n j.
Proof.
  intros Hni Hij Hnj. apply Hni. apply (ean_order_transitive M classic HM n j i Hnj).
  destruct (ean_order_total M classic HM j i); tauto.
Qed.

Theorem ehn_rows_sound rho tcap tL tA tR tw tn claims w n :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_formula_denote M rho (eph_rows_formula ax tcap tL tA tR tw tn) ->
  forall i, ~er_order M n i -> forall c, ean_field M claims w i c -> P c.
Proof.
  intros Hcap Hclaims Hw Hn H.
  assert (Step : forall i, ~er_order M n i ->
    (forall j a, ~er_order M i j -> er_order M a cap -> ean_field M claims w j a -> P a) ->
    forall c, ean_field M claims w i c -> P c).
  { intros i Hi IH c F. exact (ehn_row_sound (er_extend M i rho)
      (ren_term S tcap) (ren_term S tL) (ren_term S tA) (ren_term S tR)
      (ren_term S tw) (Var 0) claims w i c ltac:(ehn_eval A)
      ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A) IH
      (ehn_rows_at rho tcap tL tA tR tw tn n i Hn Hi H) F). }
  assert (Hbounded : forall i, ~er_order M n i -> forall c,
    er_order M c cap -> ean_field M claims w i c -> P c).
  { apply (ehn_chronological_sound M classic HM cap claims w n P HD).
    intros i Hi IH c _ F. exact (Step i Hi IH c F). }
  intros i Hi c F. apply (Step i Hi); [|exact F].
  intros j a Hj Ha Fa. exact (Hbounded j (ehn_strict_nested n i j Hi Hj) a Ha Fa).
Qed.

Lemma ehn_last_parts rho tA tw tn tc claims w n c :
  er_term_denote M rho tA claims -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_formula_denote M rho (eph_last_formula tA tw tn tc) ->
  exists i, ~er_order M n i /\ ean_field M claims w i c.
Proof.
  intros Hclaims Hw Hn Hc H. unfold eph_last_formula in H.
  apply (proj1 (enc_bounded_exists_denote M classic A rho tn _ n Hn)) in H.
  destruct H as [i [Hi H]]. apply (er_and_denote M classic) in H as [E F].
  assert (Esi : er_successor M i n).
  { apply (proj1 (erv_unary M A (er_extend M i rho) 0 (Var 0) i n ltac:(ehn_eval A))).
    apply (proj2 (er_equal_term_evaluations M A (er_extend M i rho)
      (succ (Var 0)) (ren_term S tn) E n)). ehn_eval A. }
  exists i. split; [exact (ean_successor_strict M classic HM i n Esi)|].
  exact (proj1 (ean_field_denote M classic A (er_extend M i rho)
    (ren_term S tA) (ren_term S tw) (Var 0) (ren_term S tc) claims w i c
    ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A) ltac:(ehn_eval A)) F).
Qed.

Theorem ehn_array_sound rho tcap troot tc tn tL tA tR claims n c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_formula_denote M rho (eph_array_matrix ax tcap troot tc tn tL tA tR) -> P c.
Proof.
  intros Hcap Hclaims Hn Hc H. unfold eph_array_matrix in H.
  repeat rewrite (er_and_denote M classic) in H. destruct H as [_ [_ [_ [Hrows Hlast]]]].
  destruct (er_unary_total M A 0 cap) as [w Hw].
  destruct (ehn_last_parts rho tA (succ tcap) tn tc claims w n c Hclaims
    ltac:(ehn_eval A) Hn Hc Hlast) as [i [Hi F]].
  exact (ehn_rows_sound rho tcap tL tA tR (succ tcap) tn claims w n Hcap Hclaims
    ltac:(ehn_eval A) Hn Hrows i Hi c F).
Qed.

Theorem ehn_proof_sound rho tcap troot tc c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tc c ->
  er_formula_denote M rho (eph_proof_formula ax tcap troot tc) -> P c.
Proof.
  intros Hcap Hc H. unfold eph_proof_formula in H.
  apply (er_and_denote M classic) in H as [_ H].
  apply (proj1 (enc_bounded_exists_denote M classic A rho tcap _ cap Hcap)) in H.
  destruct H as [n [Hn H]].
  destruct (er_term_total M A (er_extend M n rho)
    (eph_array_capacity_term (ren_term S tcap))) as [capacity Hcapacity].
  apply (proj1 (ehn_exists_denote M classic A 3 (er_extend M n rho)
    (eph_array_capacity_term (ren_term S tcap)) capacity _ Hcapacity)) in H.
  cbn [ehn_witnesses] in H. destruct H as (L & HLb & claims & Hclaims & R & HRb & H).
  pose (tau := er_extend M R (er_extend M claims (er_extend M L (er_extend M n rho)))).
  fold tau in H. exact (ehn_array_sound tau (eph_lift 4 tcap) (eph_lift 4 troot)
    (eph_lift 4 tc) (Var 3) (Var 2) (Var 1) (Var 0) claims n c
    ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A)
    ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A) H).
Qed.
End Arrays.

Print Assumptions ehn_rows_sound.
Print Assumptions ehn_proof_sound.
