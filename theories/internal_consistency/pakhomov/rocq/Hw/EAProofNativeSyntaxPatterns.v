(** Exact native semantics of finite syntax patterns.  Code and natural
    holes may denote arbitrary values of the original EA model. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EAAckermannNumerals
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeAtomsValues
  EAProofNativeSyntaxFork EAProofNativeSyntaxConstructors.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint eas_pattern_values M p (codes naturals : nat -> er_carrier M) output : Prop := match p with
  | EAPCode i => er_equality M output (codes i)
  | EAPNatural i => eana_atom M (naturals i) output
  | EAPFixed t => eaa_index_value M (BinNat.N.to_nat (word_code (tree_bits t))) output
  | EAPFork p q => exists a b, er_order M a output /\ er_order M b output /\ eas_fork_values M a b output /\
      eas_pattern_values M p codes naturals a /\ eas_pattern_values M q codes naturals b end.

Definition eas_unary_graph M p a c := er_formula_denote M (enc_values M [a;c])
  (eap_unary_formula p (Var 0) (Var 1)).
Definition eas_binary_graph M p a b c := er_formula_denote M (enc_values M [a;b;c])
  (eap_binary_formula p (Var 0) (Var 1) (Var 2)).
Definition eas_var_graph M n c := er_formula_denote M (enc_values M [n;c])
  (eap_h_var_formula (Var 0) (Var 1)).

Section NativePatterns.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eas_pattern_values_denote rho p codes naturals values numbers out c :
  (forall i, er_term_denote M rho (codes i) (values i)) ->
  (forall i, er_term_denote M rho (naturals i) (numbers i)) -> er_term_denote M rho out c ->
  (er_formula_denote M rho (eap_pattern_formula p codes naturals out) <-> eas_pattern_values M p values numbers c).
Proof.
  revert rho codes naturals values numbers out c. induction p as [i|i|tree|p IHp q IHq];
    intros rho codes naturals values numbers out c HC HN Hc.
  - apply er_eq_values; [exact A|exact Hc|apply HC].
  - apply eana_atom_denote; assumption || apply HN.
  - cbn [eap_pattern_formula eas_pattern_values].
    rewrite (enc_eq_value M A rho out (eap_literal (word_code (tree_bits tree))) c Hc).
    apply eana_literal_denote, HM.
  - rewrite (eas_pattern_fork_values M classic HM rho p q codes naturals out c Hc).
    assert (HP : forall a b, er_formula_denote M (er_extend M b (er_extend M a rho))
      (eap_pattern_formula p (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1)) <->
      eas_pattern_values M p values numbers a).
    { intros a b. apply IHp.
      - intro i. pose proof (HC i). unfold eap_lift_slots. enc_eval A.
      - intro i. pose proof (HN i). unfold eap_lift_slots. enc_eval A.
      - enc_eval A. }
    assert (HQ : forall a b, er_formula_denote M (er_extend M b (er_extend M a rho))
      (eap_pattern_formula q (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0)) <->
      eas_pattern_values M q values numbers b).
    { intros a b. apply IHq.
      - intro i. pose proof (HC i). unfold eap_lift_slots. enc_eval A.
      - intro i. pose proof (HN i). unfold eap_lift_slots. enc_eval A.
      - enc_eval A. }
    setoid_rewrite HP. setoid_rewrite HQ. reflexivity.
Qed.

Theorem eas_unary_graph_denote rho p ta tc a c : er_term_denote M rho ta a -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_unary_formula p ta tc) <-> eas_unary_graph M p a c).
Proof.
  intros Ha Hc. destruct (er_zero_total M A) as [z Hz]. unfold eap_unary_formula, eas_unary_graph.
  rewrite (eas_pattern_values_denote rho p (fun _ => ta) (fun _ => zero) (fun _ => a) (fun _ => z) tc c
    ltac:(intro; exact Ha) ltac:(intro; exact Hz) Hc).
  symmetry. apply eas_pattern_values_denote; [intro i|intro i|]; enc_eval A.
Qed.
Theorem eas_binary_graph_denote rho p ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_binary_formula p ta tb tc) <-> eas_binary_graph M p a b c).
Proof.
  intros Ha Hb Hc. destruct (er_zero_total M A) as [z Hz]. unfold eap_binary_formula, eas_binary_graph.
  rewrite (eas_pattern_values_denote rho p
    (fun i => match i with O => ta | _ => tb end) (fun _ => zero)
    (fun i => match i with O => a | _ => b end) (fun _ => z) tc c
    ltac:(intros [|i]; assumption) ltac:(intro; exact Hz) Hc).
  symmetry. apply eas_pattern_values_denote; [intros [|i]|intro i|]; enc_eval A.
Qed.
Theorem eas_var_graph_denote rho tn tc n c : er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_var_formula tn tc) <-> eas_var_graph M n c).
Proof.
  intros Hn Hc. destruct (er_term_total M A rho (eap_literal 4%N)) as [four Hfour].
  unfold eap_h_var_formula, eas_var_graph.
  rewrite (eas_pattern_values_denote rho eap_var_pattern (fun _ => eap_literal 4%N) (fun _ => tn)
    (fun _ => four) (fun _ => n) tc c ltac:(intro; exact Hfour) ltac:(intro; exact Hn) Hc).
  symmetry. apply eas_pattern_values_denote; [intro i|intro i|]; enc_eval A.
Qed.

End NativePatterns.
Print Assumptions eas_pattern_values_denote.
Print Assumptions eas_unary_graph_denote.
Print Assumptions eas_binary_graph_denote.
Print Assumptions eas_var_graph_denote.
