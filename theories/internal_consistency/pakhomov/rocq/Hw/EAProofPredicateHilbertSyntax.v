(** Literal frozen constructors used by the chronological Hilbert checker.
    Formula codes, justification codes and natural references are distinct. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics EAProofSyntaxPatterns.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eph_code t := word_code (tree_bits t).
Definition eph_two {A : Type} (a b : A) i := match i with O => a | _ => b end.
Definition eph_three {A : Type} (a b c : A) i := match i with O => a | S O => b | _ => c end.

Definition eph_imp_pattern := EAPFork (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eph_all_pattern := EAPFork (EAPFixed (Atom 6)) (EAPCode 0).
Definition eph_ax_pattern := EAPFork (EAPFixed (Atom 0)) (EAPCode 0).
Definition eph_mp_pattern := EAPFork (EAPFixed (Atom 1)) (EAPFork (EAPNatural 0) (EAPNatural 1)).
Definition eph_gen_pattern := EAPFork (EAPFixed (Atom 2)) (EAPNatural 0).
Definition eph_cons_pattern := EAPFork (EAPFork (EAPCode 0) (EAPCode 1)) (EAPCode 2).

Definition eph_imp_formula a b c := eap_pattern_formula eph_imp_pattern (eph_two a b) (fun _ => zero) c.
Definition eph_all_formula a c := eap_pattern_formula eph_all_pattern (fun _ => a) (fun _ => zero) c.
Definition eph_ax_formula a c := eap_pattern_formula eph_ax_pattern (fun _ => a) (fun _ => zero) c.
Definition eph_mp_formula i j c := eap_pattern_formula eph_mp_pattern (fun _ => zero) (eph_two i j) c.
Definition eph_gen_formula i c := eap_pattern_formula eph_gen_pattern (fun _ => zero) (fun _ => i) c.
Definition eph_cons_formula a r d c :=
  eap_pattern_formula eph_cons_pattern (eph_three a r d) (fun _ => zero) c.

Lemma eph_imp_bounded a b c : bounded (eph_imp_formula a b c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_all_bounded a c : bounded (eph_all_formula a c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_ax_bounded a c : bounded (eph_ax_formula a c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_mp_bounded i j c : bounded (eph_mp_formula i j c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_gen_bounded i c : bounded (eph_gen_formula i c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eph_cons_bounded a r d c : bounded (eph_cons_formula a r d c).
Proof. apply eap_pattern_bounded. Qed.

Lemma eph_imp_language a b c : term_wf TEA a = true -> term_wf TEA b = true ->
  term_wf TEA c = true -> formula_wf TEA (eph_imp_formula a b c) = true.
Proof. intros Ha Hb Hc. apply eap_pattern_language; [intros [|i]; assumption|reflexivity|exact Hc]. Qed.
Lemma eph_all_language a c : term_wf TEA a = true -> term_wf TEA c = true ->
  formula_wf TEA (eph_all_formula a c) = true.
Proof. intros Ha Hc. apply eap_pattern_language; [intro i; exact Ha|reflexivity|exact Hc]. Qed.
Lemma eph_ax_language a c : term_wf TEA a = true -> term_wf TEA c = true ->
  formula_wf TEA (eph_ax_formula a c) = true.
Proof. intros Ha Hc. apply eap_pattern_language; [intro i; exact Ha|reflexivity|exact Hc]. Qed.
Lemma eph_mp_language i j c : term_wf TEA i = true -> term_wf TEA j = true ->
  term_wf TEA c = true -> formula_wf TEA (eph_mp_formula i j c) = true.
Proof. intros Hi Hj Hc. apply eap_pattern_language; [reflexivity|intros [|k]; assumption|exact Hc]. Qed.
Lemma eph_gen_language i c : term_wf TEA i = true -> term_wf TEA c = true ->
  formula_wf TEA (eph_gen_formula i c) = true.
Proof. intros Hi Hc. apply eap_pattern_language; [reflexivity|intro k; exact Hi|exact Hc]. Qed.
Lemma eph_cons_language a r d c : term_wf TEA a = true -> term_wf TEA r = true ->
  term_wf TEA d = true -> term_wf TEA c = true -> formula_wf TEA (eph_cons_formula a r d c) = true.
Proof. intros Ha Hr Hd Hc. apply eap_pattern_language;
  [intros [|[|i]]; assumption|reflexivity|exact Hc]. Qed.

Theorem eph_imp_correct rho a b c p q :
  term_denote rho a = eph_code (enc_formula p) ->
  term_denote rho b = eph_code (enc_formula q) ->
  (formula_denote rho (eph_imp_formula a b c) <-> term_denote rho c = eph_code (enc_formula (Imp p q))).
Proof.
  intros Ha Hb. exact (@eap_pattern_correct rho eph_imp_pattern (eph_two a b) (fun _ => zero)
    (eph_two (enc_formula p) (enc_formula q)) (fun _ => 0%nat) c
    ltac:(intros [|i]; assumption) ltac:(reflexivity)).
Qed.

Theorem eph_all_correct rho a c p : term_denote rho a = eph_code (enc_formula p) ->
  (formula_denote rho (eph_all_formula a c) <-> term_denote rho c = eph_code (enc_formula (All p))).
Proof.
  intro Ha. exact (@eap_pattern_correct rho eph_all_pattern (fun _ => a) (fun _ => zero)
    (fun _ => enc_formula p) (fun _ => 0%nat) c ltac:(intro i; exact Ha) ltac:(reflexivity)).
Qed.

Theorem eph_ax_correct rho a c tag : term_denote rho a = eph_code (enc_axiom tag) ->
  (formula_denote rho (eph_ax_formula a c) <-> term_denote rho c = eph_code (enc_justification (Ax tag))).
Proof.
  intro Ha. exact (@eap_pattern_correct rho eph_ax_pattern (fun _ => a) (fun _ => zero)
    (fun _ => enc_axiom tag) (fun _ => 0%nat) c ltac:(intro i; exact Ha) ltac:(reflexivity)).
Qed.

Theorem eph_mp_correct rho i j c k l :
  term_denote rho i = N.of_nat k -> term_denote rho j = N.of_nat l ->
  (formula_denote rho (eph_mp_formula i j c) <->
    term_denote rho c = eph_code (enc_justification (MP k l))).
Proof.
  intros Hi Hj. unfold eph_mp_formula, eph_mp_pattern. cbn [eap_pattern_formula].
  (** The code-hole family is unused.  Set it to an encoded tree so the
      generic pattern theorem has its uniform, fully typed premises. *)
  change (formula_denote rho (eap_pattern_formula eph_mp_pattern
      (fun _ => eap_literal (eph_code (Atom 0))) (eph_two i j) c) <->
    term_denote rho c = eph_code (enc_justification (MP k l))).
  exact (@eap_pattern_correct rho eph_mp_pattern (fun _ => eap_literal (eph_code (Atom 0)))
    (eph_two i j) (fun _ => Atom 0) (eph_two k l) c
    ltac:(intro h; apply eap_literal_denote) ltac:(intros [|h]; assumption)).
Qed.

Theorem eph_gen_correct rho i c k : term_denote rho i = N.of_nat k ->
  (formula_denote rho (eph_gen_formula i c) <-> term_denote rho c = eph_code (enc_justification (Gen k))).
Proof.
  intro Hi. change (formula_denote rho (eap_pattern_formula eph_gen_pattern
      (fun _ => eap_literal (eph_code (Atom 0))) (fun _ => i) c) <->
    term_denote rho c = eph_code (enc_justification (Gen k))).
  exact (@eap_pattern_correct rho eph_gen_pattern (fun _ => eap_literal (eph_code (Atom 0)))
    (fun _ => i) (fun _ => Atom 0) (fun _ => k) c
    ltac:(intro h; apply eap_literal_denote) ltac:(intro h; exact Hi)).
Qed.

Theorem eph_cons_correct rho a r d c p why rest :
  term_denote rho a = eph_code (enc_formula p) ->
  term_denote rho r = eph_code (enc_justification why) ->
  term_denote rho d = eph_code (enc_proof rest) ->
  (formula_denote rho (eph_cons_formula a r d c) <->
    term_denote rho c = eph_code (enc_proof (Line p why :: rest))).
Proof.
  intros Ha Hr Hd. exact (@eap_pattern_correct rho eph_cons_pattern (eph_three a r d) (fun _ => zero)
    (eph_three (enc_formula p) (enc_justification why) (enc_proof rest)) (fun _ => 0%nat) c
    ltac:(intros [|[|i]]; assumption) ltac:(reflexivity)).
Qed.

Theorem eph_formula_code_injective p q : eph_code (enc_formula p) = eph_code (enc_formula q) -> p = q.
Proof.
  intro H. apply enc_formula_injective. unfold eph_code, word_code in H.
  injection H as H. apply tree_code_injective, H.
Qed.
Theorem eph_reason_code_injective r s :
  eph_code (enc_justification r) = eph_code (enc_justification s) -> r = s.
Proof.
  intro H. apply enc_justification_injective. unfold eph_code, word_code in H.
  injection H as H. apply tree_code_injective, H.
Qed.

Example eph_mp_template_delta0 : delta0b TEA (eph_mp_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.
Example eph_mp_template_scoped : scoped 3 (eph_mp_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.
Example eph_cons_template_delta0 : delta0b TEA (eph_cons_formula (Var 0) (Var 1) (Var 2) (Var 3)) = true.
Proof. reflexivity. Qed.

Print Assumptions eph_imp_correct.
Print Assumptions eph_ax_correct.
Print Assumptions eph_mp_correct.
Print Assumptions eph_gen_correct.
Print Assumptions eph_cons_correct.
Print Assumptions eph_mp_template_scoped.
