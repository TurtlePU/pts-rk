(** Exact arithmetic graph of the frozen [numeral] syntax recursion.
    The packed array stores literal formula codes, including every expanded
    successor clause.  The input index is not substituted for that syntax. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas ComputationTraces
  EAProofSyntaxV1 EAProofSyntaxPatterns EAProofSyntaxPatternSemantics
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxHConstructors
  EAProofPredicateDirectAxioms.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_pat_ex p := eap_pat_not (eap_pat_all (eap_pat_not p)).
Definition eap_numeral_step_pattern := eap_pat_ex
  (eap_pat_and (EAPCode 0) (EAPFixed (enc_formula (successor (Var 0) (Var 1))))).
Definition eap_numeral_code n := word_code (tree_bits (enc_formula (numeral n))).
Definition eap_numeral_initial := eap_literal (eap_numeral_code 0).
Definition eap_numeral_relation := eap_u_relation eap_numeral_step_pattern.
Definition eap_numeral_step_formula := eap_unary_formula eap_numeral_step_pattern (Var 1) (Var 0).
Definition eap_numeral_capacity n c := exp2 (mul (succ c) (succ n)).
Definition eap_numeral_formula n c :=
  bounded_exists (eap_numeral_capacity n c)
    (And
      (trace_formula (Var 0) (succ (ren_term S c)) (ren_term S n)
        eap_numeral_initial (ren_term S c) eap_numeral_step_formula)
      (field_formula (Var 0) (succ (ren_term S c)) zero (ren_term S c))).

Lemma eap_numeral_step_bounded : bounded eap_numeral_step_formula.
Proof. apply eap_pattern_bounded. Qed.
Lemma eap_numeral_bounded n c : bounded (eap_numeral_formula n c).
Proof. apply bounded_exists_bounded, arithmetic_bounded_and;
  [apply trace_formula_bounded, eap_numeral_step_bounded | apply field_formula_bounded]. Qed.

Lemma eap_numeral_step_correct n c :
  eap_numeral_relation (eap_numeral_code n) c <-> c = eap_numeral_code (S n).
Proof. apply eap_u_relation_correct. Qed.
Lemma eap_numeral_step_denote rho a b :
  trace_relation_denote rho eap_numeral_step_formula a b <-> eap_numeral_relation a b.
Proof. apply eap_unary_denote. Qed.

Lemma eap_numeral_code_increases n : eap_numeral_code n < eap_numeral_code (S n).
Proof.
  unfold eap_numeral_code. apply eap_subtree_right_strict.
  cbn [numeral Ex And enc_formula]. eauto 12 using EAPSubSelf, EAPSubLeft, EAPSubRight.
Qed.
Lemma eap_numeral_code_monotone n m : (n <= m)%nat -> eap_numeral_code n <= eap_numeral_code m.
Proof.
  intro H. induction H; [reflexivity |]. pose proof (eap_numeral_code_increases m). lia.
Qed.

Fixpoint eap_numeral_codes n := match n with
  | O => [eap_numeral_code 0] | S k => eap_numeral_code (S k) :: eap_numeral_codes k end.
Lemma eap_numeral_codes_length n : length (eap_numeral_codes n) = S n.
Proof. induction n; cbn; congruence. Qed.
Lemma eap_numeral_codes_nth n i : (i <= n)%nat ->
  nth i (eap_numeral_codes n) 0 = eap_numeral_code (n-i).
Proof.
  revert i. induction n as [|n IH]; intros [|i] Hi; cbn [eap_numeral_codes nth]; try lia.
  - reflexivity.
  - now rewrite Nat.sub_0_r.
  - apply IH. lia.
Qed.
Lemma eap_numeral_codes_bounded n : Forall (fun c => c <= eap_numeral_code n) (eap_numeral_codes n).
Proof.
  induction n as [|n IH]; cbn [eap_numeral_codes].
  - constructor; [reflexivity | constructor].
  - constructor; [reflexivity |]. eapply Forall_impl; [|exact IH].
    intros c Hc. cbn beta in Hc. pose proof (eap_numeral_code_increases n). lia.
Qed.
Lemma eap_numeral_list_trace n :
  list_trace eap_numeral_relation (eap_numeral_code n) n (eap_numeral_code 0) (eap_numeral_codes n).
Proof.
  split; [apply eap_numeral_codes_length |]. split.
  - rewrite eap_numeral_codes_nth by lia. now rewrite Nat.sub_diag.
  - split; [apply eap_numeral_codes_bounded |]. intros i Hi.
    rewrite !eap_numeral_codes_nth by lia. rewrite eap_numeral_step_correct.
    replace (n-i)%nat with (S (n-S i)) by lia. reflexivity.
Qed.

Lemma eap_numeral_trace_sound B w n A :
  bounded_trace eap_numeral_relation B w n (eap_numeral_code 0) A ->
  field_at w A 0 = eap_numeral_code n.
Proof.
  intros [_ [Hinit [_ Hsteps]]].
  assert (Hstate : forall j, (j <= n)%nat -> field_at w A (n-j) = eap_numeral_code j).
  { intro j. induction j as [|j IH]; intro Hj.
    - rewrite Nat.sub_0_r. exact Hinit.
    - specialize (Hsteps (n-S j)%nat ltac:(lia)).
      replace (S (n-S j))%nat with (n-j)%nat in Hsteps by lia.
      rewrite IH in Hsteps by lia. now apply eap_numeral_step_correct in Hsteps. }
  specialize (Hstate n ltac:(lia)). now rewrite Nat.sub_diag in Hstate.
Qed.

Lemma eap_numeral_trace_complete n :
  let c := eap_numeral_code n in let w := N.to_nat (N.succ c) in
  exists A, bounded_trace eap_numeral_relation c w n (eap_numeral_code 0) A /\ field_at w A 0 = c.
Proof.
  intros c w. assert (Hw : c < field_base w).
  { unfold w, field_base, pow2. rewrite N2Nat.id. pose proof (eap_pow_exponent_bound (N.succ c)). lia. }
  exists (pack_fields w (eap_numeral_codes n)). split.
  - apply list_trace_pack with (B := c); [exact Hw | apply eap_numeral_list_trace].
  - assert (Hd : digits_bounded (field_base w) (eap_numeral_codes n)).
    { eapply Forall_impl; [|apply eap_numeral_codes_bounded]. intros x Hx. unfold c in *. lia. }
    rewrite field_at_pack by exact Hd. rewrite eap_numeral_codes_nth by lia.
    now rewrite Nat.sub_0_r.
Qed.

Lemma eap_numeral_trace_denote rho A w n B :
  formula_denote rho (trace_formula A w n eap_numeral_initial B eap_numeral_step_formula) <->
  bounded_trace eap_numeral_relation (term_denote rho B) (N.to_nat (term_denote rho w))
    (N.to_nat (term_denote rho n)) (eap_numeral_code 0) (term_denote rho A).
Proof.
  rewrite trace_formula_denote by apply eap_numeral_step_bounded.
  unfold eap_numeral_initial. rewrite eap_literal_denote.
  unfold bounded_trace. setoid_rewrite eap_numeral_step_denote. reflexivity.
Qed.
Lemma eap_numeral_denote rho n c :
  formula_denote rho (eap_numeral_formula n c) <->
  exists A, A <= 2 ^ (N.succ (term_denote rho c) * N.succ (term_denote rho n)) /\
    bounded_trace eap_numeral_relation (term_denote rho c) (N.to_nat (N.succ (term_denote rho c)))
      (N.to_nat (term_denote rho n)) (eap_numeral_code 0) A /\
    term_denote rho c = field_at (N.to_nat (N.succ (term_denote rho c))) A 0.
Proof.
  unfold eap_numeral_formula.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, arithmetic_bounded_and;
    [apply trace_formula_bounded, eap_numeral_step_bounded | apply field_formula_bounded]).
  setoid_rewrite conjunction_denote; try (apply bounded_formula_denote_dec;
    first [apply trace_formula_bounded, eap_numeral_step_bounded | apply field_formula_bounded]).
  setoid_rewrite eap_numeral_trace_denote. setoid_rewrite field_formula_access.
  cbn [term_denote succ zero arithmetic_fn1 extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_numeral_capacity. cbn [term_denote exp2 mul succ arithmetic_fn1 arithmetic_fn2]. reflexivity.
Qed.

Theorem eap_numeral_correct rho n c :
  formula_denote rho (eap_numeral_formula n c) <->
  term_denote rho c = word_code (tree_bits (enc_formula (numeral (N.to_nat (term_denote rho n))))).
Proof.
  rewrite eap_numeral_denote. split.
  - intros (A & Hbound & Htrace & Hc). rewrite Hc. now apply eap_numeral_trace_sound in Htrace.
  - intro Hc. change (term_denote rho c = eap_numeral_code (N.to_nat (term_denote rho n))) in Hc.
    destruct (eap_numeral_trace_complete (N.to_nat (term_denote rho n))) as (A & Htrace & Hend).
    exists A. rewrite Hc. split.
    + pose proof (bounded_trace_capacity Htrace) as Hbound.
      unfold pow2 in Hbound. rewrite Nat2N.inj_mul, Nat2N.inj_succ, !N2Nat.id in Hbound. lia.
    + split; [exact Htrace | symmetry; exact Hend].
Qed.

Example eap_numeral_template_delta0 : delta0b TEA (eap_numeral_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_numeral_template_scoped : scoped 2 (eap_numeral_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Print Assumptions eap_numeral_correct.
Print Assumptions eap_numeral_template_delta0.
Print Assumptions eap_numeral_template_scoped.
