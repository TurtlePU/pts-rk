(** Native soundness of the literal Ax/MP/Gen numerical clauses.  The
    semantic laws supplied here concern the actual guarded axiom graph and
    actual frozen constructor formulas; no decoded Rocq proof is used. *)
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeFieldSemantics
  EANativeFields EAProofPredicateHilbertSyntax EAProofPredicateHilbertBindings
  EAProofPredicateHilbertRules EAProofNativeHilbertBindings.
Unset Implicit Arguments.

Record ehn_rule_laws (M : ea_rel_structure) (cap : er_carrier M)
    (P : er_carrier M -> Prop) (ax : term -> term -> formula) : Prop := {
  ehn_axiom_law : forall rho ta tc a c,
    er_term_denote M rho ta a -> er_term_denote M rho tc c ->
    er_order M a cap -> er_order M c cap -> er_formula_denote M rho (ax ta tc) -> P c;
  ehn_implication_law : forall rho ta tb tc a b c,
    er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
    er_order M a cap -> er_order M b cap -> er_order M c cap ->
    er_formula_denote M rho (eph_imp_formula ta tb tc) -> P c -> P a -> P b;
  ehn_universal_law : forall rho ta tc a c,
    er_term_denote M rho ta a -> er_term_denote M rho tc c ->
    er_order M a cap -> er_order M c cap ->
    er_formula_denote M rho (eph_all_formula ta tc) -> P a -> P c
}.

Section Rules.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (cap : er_carrier M) (P : er_carrier M -> Prop)
  (ax : term -> term -> formula) (HL : ehn_rule_laws M cap P ax).
Let A := er_model_algebra M HM.

Lemma ehn_mp_clause_sound rho tcap tA tw tn tc tr claims w n c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tw w -> er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_order M c cap ->
  (forall i a, ~er_order M n i -> er_order M a cap -> ean_field M claims w i a -> P a) ->
  er_formula_denote M rho (eph_mp_clause tcap tA tw tn tc tr) -> P c.
Proof.
  intros Hcap HA Hw Hn Hc Hbound IH H. unfold eph_mp_clause in H.
  apply (proj1 (ehn_exists_denote M classic A 4 rho tcap cap _ Hcap)) in H.
  cbn [ehn_witnesses] in H.
  destruct H as (i & Hi & j & Hj & ai & Hai & aj & Haj & H).
  pose (tau := er_extend M aj (er_extend M ai (er_extend M j (er_extend M i rho)))).
  fold tau in H. unfold eph_mp_matrix in H.
  repeat rewrite (er_and_denote M classic) in H.
  destruct H as [Hsi [Hsj [Fi [Fj [_ Himp]]]]].
  destruct (er_unary_total M A 0 i) as [si Esi], (er_unary_total M A 0 j) as [sj Esj].
  apply (proj1 (er_le_values M A tau (succ (Var 3)) (eph_lift 4 tn) si n
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Hsi.
  apply (proj1 (er_le_values M A tau (succ (Var 2)) (eph_lift 4 tn) sj n
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Hsj.
  apply (proj1 (ean_field_denote M classic A tau (eph_lift 4 tA) (eph_lift 4 tw)
    (Var 3) (Var 1) claims w i ai ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A)
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Fi.
  apply (proj1 (ean_field_denote M classic A tau (eph_lift 4 tA) (eph_lift 4 tw)
    (Var 2) (Var 0) claims w j aj ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A)
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Fj.
  apply (ehn_implication_law M cap P ax HL tau (Var 0) (eph_lift 4 tc) (Var 1)
    aj c ai ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A) Haj Hbound Hai Himp).
  - apply (IH i ai); try assumption. intro Hni.
    exact (ean_successor_strict M classic HM i si Esi
      (ean_order_transitive M classic HM si n i Hsi Hni)).
  - apply (IH j aj); try assumption. intro Hnj.
    exact (ean_successor_strict M classic HM j sj Esj
      (ean_order_transitive M classic HM sj n j Hsj Hnj)).
Qed.

Lemma ehn_gen_clause_sound rho tcap tA tw tn tc tr claims w n c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tw w -> er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_order M c cap ->
  (forall i a, ~er_order M n i -> er_order M a cap -> ean_field M claims w i a -> P a) ->
  er_formula_denote M rho (eph_gen_clause tcap tA tw tn tc tr) -> P c.
Proof.
  intros Hcap HA Hw Hn Hc Hbound IH H. unfold eph_gen_clause in H.
  apply (proj1 (ehn_exists_denote M classic A 2 rho tcap cap _ Hcap)) in H.
  cbn [ehn_witnesses] in H. destruct H as (i & Hi & ai & Hai & H).
  pose (tau := er_extend M ai (er_extend M i rho)). fold tau in H.
  unfold eph_gen_matrix in H. repeat rewrite (er_and_denote M classic) in H.
  destruct H as [Hsi [Fi [_ Hall]]]. destruct (er_unary_total M A 0 i) as [si Esi].
  apply (proj1 (er_le_values M A tau (succ (Var 1)) (eph_lift 2 tn) si n
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Hsi.
  apply (proj1 (ean_field_denote M classic A tau (eph_lift 2 tA) (eph_lift 2 tw)
    (Var 1) (Var 0) claims w i ai ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A)
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A))) in Fi.
  apply (ehn_universal_law M cap P ax HL tau (Var 0) (eph_lift 2 tc) ai c
    ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A) Hai Hbound Hall).
  apply (IH i ai); try assumption. intro Hni.
  exact (ean_successor_strict M classic HM i si Esi
    (ean_order_transitive M classic HM si n i Hsi Hni)).
Qed.

Lemma ehn_ax_clause_sound rho tcap tc tr c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tc c -> er_order M c cap ->
  er_formula_denote M rho (eph_ax_clause ax tcap tc tr) -> P c.
Proof.
  intros Hcap Hc Hbound H. unfold eph_ax_clause in H.
  apply (proj1 (enc_bounded_exists_denote M classic A rho tcap _ cap Hcap)) in H.
  destruct H as [a [Ha H]]. apply (er_and_denote M classic) in H as [H _].
  exact (ehn_axiom_law M cap P ax HL (er_extend M a rho) (Var 0) (ren_term S tc)
    a c ltac:(try unfold tau; ehn_eval A) ltac:(try unfold tau; ehn_eval A) Ha Hbound H).
Qed.

Theorem ehn_rule_sound rho tcap tA tw tn tc tr claims w n c :
  er_term_denote M rho tcap cap -> er_term_denote M rho tA claims ->
  er_term_denote M rho tw w -> er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  er_order M c cap ->
  (forall i a, ~er_order M n i -> er_order M a cap -> ean_field M claims w i a -> P a) ->
  er_formula_denote M rho (eph_rule_formula ax tcap tA tw tn tc tr) -> P c.
Proof.
  intros Hcap HA Hw Hn Hc Hbound IH H. unfold eph_rule_formula in H.
  repeat rewrite (er_or_denote M classic) in H. destruct H as [H|[H|H]].
  - exact (ehn_ax_clause_sound rho tcap tc tr c Hcap Hc Hbound H).
  - exact (ehn_mp_clause_sound rho tcap tA tw tn tc tr claims w n c Hcap HA Hw Hn Hc Hbound IH H).
  - exact (ehn_gen_clause_sound rho tcap tA tw tn tc tr claims w n c Hcap HA Hw Hn Hc Hbound IH H).
Qed.
End Rules.

Print Assumptions ehn_rule_sound.
