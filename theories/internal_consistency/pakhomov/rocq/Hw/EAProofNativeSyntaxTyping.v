(** Compositional H typing for arbitrary native codes.  The constructors
    assemble bounded diagrams without decoding a model value externally. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories BinaryCodec ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped
  EAProofNativeAtomsVariable EAProofNativeDiagramRows EAProofNativeDiagramClosure.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_h_typed M term_root c := er_formula_denote M (enc_values M [c])
  (eap_h_diagram_formula term_root (Var 0)).

Section Typing.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eas_h_typed_denote rho term_root tc c : er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_diagram_formula term_root tc) <-> eas_h_typed M term_root c).
Proof.
  intro Hc. unfold eas_h_typed. split; intro H.
  - destruct (eas_h_graph_has_diagram M classic HM rho term_root tc c Hc H) as [T [F [HC Hroot]]].
    exact (eas_h_graph_from_diagram M classic HM (enc_values M [c]) term_root (Var 0) c T F
      ltac:(enc_eval A) HC Hroot).
  - destruct (eas_h_graph_has_diagram M classic HM (enc_values M [c]) term_root (Var 0) c
      ltac:(enc_eval A) H) as [T [F [HC Hroot]]].
    exact (eas_h_graph_from_diagram M classic HM rho term_root tc c T F Hc HC Hroot).
Qed.

Lemma eas_h_typed_diagram term_root c : eas_h_typed M term_root c ->
  exists T F, eas_h_closed M c T F /\ eaa_member M c (if term_root then T else F).
Proof. apply (eas_h_graph_has_diagram M classic HM (enc_values M [c]) term_root (Var 0) c ltac:(enc_eval A)). Qed.

Theorem eas_h_var_typed n c : eas_var_graph M n c -> eas_h_typed M true c.
Proof.
  intro Hvar. destruct (er_zero_total M A) as [z Hz].
  assert (HC : eas_h_closed M z z z).
  { constructor; intros x _ Hbit; exfalso; exact (eaa_member_zero M classic HM x z Hz Hbit). }
  apply (eas_h_graph_build M classic HM (enc_values M [c]) true (Var 0) c z z z z z z
    ltac:(enc_eval A) (ean_zero_le M classic HM z c Hz) (ean_zero_le M classic HM z c Hz) HC HC).
  intros T F _ _ _ _. left. exists n. split; [|exact Hvar].
  exact (eana_var_payload_bound M classic HM n c Hvar).
Qed.

Lemma eas_unary_child_strict p q a c :
  (eaw_code_occurs 0 p \/ eaw_code_occurs 0 q) ->
  eas_unary_graph M (EAPFork p q) a c -> ~er_order M c a.
Proof.
  intros Hpath Hgraph. exact (eaw_pattern_code_strict M classic HM 0 p q Hpath
    (enc_values M [a;c]) (fun _ => Var 0) (fun _ => zero) (Var 1) c a
    ltac:(enc_eval A) ltac:(enc_eval A) Hgraph).
Qed.
Lemma eas_binary_child_strict i p q a b c :
  (eaw_code_occurs i p \/ eaw_code_occurs i q) ->
  eas_binary_graph M (EAPFork p q) a b c -> ~er_order M c (if Nat.eqb i 0 then a else b).
Proof.
  intros Hpath Hgraph. apply (eaw_pattern_code_strict M classic HM i p q Hpath
    (enc_values M [a;b;c]) (fun j => match j with O => Var 0 | _ => Var 1 end)
    (fun _ => zero) (Var 2) c (if Nat.eqb i 0 then a else b));
    [enc_eval A|destruct i; enc_eval A|exact Hgraph].
Qed.

Lemma eas_h_unary_typed input_root output_root p a c :
  eas_h_typed M input_root a -> eas_unary_graph M p a c -> ~er_order M c a ->
  (forall T F, eas_h_unary_step M p (if input_root then T else F) c ->
    ead_root_step M output_root T F c) -> eas_h_typed M output_root c.
Proof.
  intros Ha Hgraph Hca Hstep. destruct (eas_h_typed_diagram input_root a Ha) as [T [F [HC Hbit]]].
  assert (Hac : er_order M a c) by (destruct (ean_order_total M classic HM a c); tauto).
  apply (eas_h_graph_build M classic HM (enc_values M [c]) output_root (Var 0) c a T F a T F
    ltac:(enc_eval A) Hac Hac HC HC). intros T' F' HT HF _ _. apply Hstep.
  exists a. split; [exact Hca|]. split; [|exact Hgraph].
  destruct input_root; [apply HT|apply HF]; solve [apply ean_order_reflexive; assumption | exact Hbit].
Qed.

Lemma eas_h_binary_typed input_root p a b c :
  eas_h_typed M input_root a -> eas_h_typed M input_root b -> eas_binary_graph M p a b c ->
  ~er_order M c a -> ~er_order M c b ->
  (forall T F, eas_h_binary_step M p (if input_root then T else F) c -> eas_h_formula_step M T F c) ->
  eas_h_typed M false c.
Proof.
  intros Ha Hb Hgraph Hca Hcb Hstep.
  destruct (eas_h_typed_diagram input_root a Ha) as [T1 [F1 [HC1 Hbit1]]].
  destruct (eas_h_typed_diagram input_root b Hb) as [T2 [F2 [HC2 Hbit2]]].
  assert (Hac : er_order M a c) by (destruct (ean_order_total M classic HM a c); tauto).
  assert (Hbc : er_order M b c) by (destruct (ean_order_total M classic HM b c); tauto).
  apply (eas_h_graph_build M classic HM (enc_values M [c]) false (Var 0) c a T1 F1 b T2 F2
    ltac:(enc_eval A) Hac Hbc HC1 HC2). intros T F HT1 HF1 HT2 HF2. apply Hstep.
  exists a,b. split; [exact Hca|]. split; [exact Hcb|]. split.
  - destruct input_root; [apply HT1|apply HF1]; solve [apply ean_order_reflexive; assumption | exact Hbit1].
  - split; [|exact Hgraph].
    destruct input_root; [apply HT2|apply HF2]; solve [apply ean_order_reflexive; assumption | exact Hbit2].
Qed.

Theorem eas_h_vh_typed a c : eas_h_typed M true a ->
  eas_unary_graph M eap_vh_pattern a c -> eas_h_typed M true c.
Proof.
  intros Ha Hg. apply (eas_h_unary_typed true true eap_vh_pattern a c Ha Hg).
  - eapply eas_unary_child_strict; [right; apply EAWCodeRight, EAWCodeHere|exact Hg].
  - intros T F H. now right.
Qed.
Theorem eas_h_not_typed a c : eas_h_typed M false a ->
  eas_unary_graph M eap_not_pattern a c -> eas_h_typed M false c.
Proof.
  intros Ha Hg. apply (eas_h_unary_typed false false eap_not_pattern a c Ha Hg).
  - eapply eas_unary_child_strict; [right; apply EAWCodeHere|exact Hg].
  - intros T F H. right; right; right; now left.
Qed.
Theorem eas_h_all_typed a c : eas_h_typed M false a ->
  eas_unary_graph M eap_all_pattern a c -> eas_h_typed M false c.
Proof.
  intros Ha Hg. apply (eas_h_unary_typed false false eap_all_pattern a c Ha Hg).
  - eapply eas_unary_child_strict; [right; apply EAWCodeHere|exact Hg].
  - intros T F H. right; right; right; now right.
Qed.
Theorem eas_h_eq_typed a b c : eas_h_typed M true a -> eas_h_typed M true b ->
  eas_binary_graph M eap_eq_pattern a b c -> eas_h_typed M false c.
Proof.
  intros Ha Hb Hg. apply (eas_h_binary_typed true eap_eq_pattern a b c Ha Hb Hg).
  - apply (eas_binary_child_strict 0 (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)) a b c); [right; apply EAWCodeLeft, EAWCodeHere|exact Hg].
  - apply (eas_binary_child_strict 1 (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)) a b c); [right; apply EAWCodeRight, EAWCodeHere|exact Hg].
  - intros T F H. now left.
Qed.
Theorem eas_h_mem_typed a b c : eas_h_typed M true a -> eas_h_typed M true b ->
  eas_binary_graph M eap_mem_pattern a b c -> eas_h_typed M false c.
Proof.
  intros Ha Hb Hg. apply (eas_h_binary_typed true eap_mem_pattern a b c Ha Hb Hg).
  - apply (eas_binary_child_strict 0 (EAPFixed (Atom 2)) (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))) a b c); [right; apply EAWCodeRight, EAWCodeLeft, EAWCodeHere|exact Hg].
  - apply (eas_binary_child_strict 1 (EAPFixed (Atom 2)) (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))) a b c); [right; apply EAWCodeRight, EAWCodeRight, EAWCodeHere|exact Hg].
  - intros T F H. right; now left.
Qed.
Theorem eas_h_imp_typed a b c : eas_h_typed M false a -> eas_h_typed M false b ->
  eas_binary_graph M eap_imp_pattern a b c -> eas_h_typed M false c.
Proof.
  intros Ha Hb Hg. apply (eas_h_binary_typed false eap_imp_pattern a b c Ha Hb Hg).
  - apply (eas_binary_child_strict 0 (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1)) a b c); [right; apply EAWCodeLeft, EAWCodeHere|exact Hg].
  - apply (eas_binary_child_strict 1 (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1)) a b c); [right; apply EAWCodeRight, EAWCodeHere|exact Hg].
  - intros T F H. right; right; now left.
Qed.

End Typing.
Print Assumptions eas_h_var_typed.
Print Assumptions eas_h_vh_typed.
Print Assumptions eas_h_eq_typed.
Print Assumptions eas_h_mem_typed.
Print Assumptions eas_h_imp_typed.
Print Assumptions eas_h_not_typed.
Print Assumptions eas_h_all_typed.
