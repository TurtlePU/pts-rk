(** An actual bounded arithmetic graph for the frozen untyped tree decoder.
    A finite Boolean diagram selects the root and all necessary children;
    local Atom/Fork equations are checked at every selected numerical code.
    Strict decrease follows from the frozen sentinel encoding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1 EAProofSyntaxAtoms
  EAProofSyntaxAtomsCorrect EAProofSyntaxTable.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_tree_step_formula (table c : term) : formula :=
  Or (bounded_exists c (eap_atom_formula (Var 0) (ren_term S c)))
    (bounded_exists c (bounded_exists (ren_term S c)
      (And (eap_fork_formula (Var 1) (Var 0) (ren_term S (ren_term S c)))
        (And (eap_selected_formula (ren_term S (ren_term S table)) (Var 1))
          (eap_selected_formula (ren_term S (ren_term S table)) (Var 0)))))).

Definition eap_tree_formula (c : term) : formula :=
  bounded_exists (exp2 (succ c))
    (And (eap_selected_formula (Var 0) (ren_term S c))
      (bounded_forall (ren_term S c)
        (Imp (eap_selected_formula (Var 1) (Var 0))
          (eap_tree_step_formula (Var 1) (Var 0))))).

Lemma eap_tree_step_bounded table c : bounded (eap_tree_step_formula table c).
Proof.
  unfold eap_tree_step_formula, Or. apply B_Imp.
  - apply B_Not, bounded_exists_bounded, eap_atom_bounded.
  - apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and.
    + apply eap_fork_bounded.
    + apply arithmetic_bounded_and; apply eap_selected_bounded.
Qed.
Lemma eap_tree_bounded c : bounded (eap_tree_formula c).
Proof.
  apply bounded_exists_bounded, arithmetic_bounded_and; [apply eap_selected_bounded |].
  apply bounded_forall_bounded, B_Imp; [apply eap_selected_bounded | apply eap_tree_step_bounded].
Qed.
Lemma eap_tree_step_language table c :
  term_wf TEA table = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_tree_step_formula table c) = true.
Proof.
  intros Ht Hc. unfold eap_tree_step_formula, Or; cbn [formula_wf].
  rewrite bounded_exists_language.
  - rewrite bounded_exists_language; [reflexivity | exact Hc |].
    apply bounded_exists_language; [now rewrite term_wf_ren |].
    unfold And; cbn [formula_wf]. rewrite eap_fork_language by
      (repeat rewrite term_wf_ren; auto).
    repeat rewrite eap_selected_language by (repeat rewrite term_wf_ren; auto).
    reflexivity.
  - exact Hc.
  - apply eap_atom_language; [reflexivity | now rewrite term_wf_ren].
Qed.
Lemma eap_tree_language c : term_wf TEA c = true -> formula_wf TEA (eap_tree_formula c) = true.
Proof.
  intro Hc. unfold eap_tree_formula. apply bounded_exists_language.
  - unfold exp2, succ; cbn. exact Hc.
  - unfold And; cbn [formula_wf]. rewrite eap_selected_language by
      (rewrite ?term_wf_ren; auto).
    rewrite bounded_forall_language; [reflexivity | now rewrite term_wf_ren |].
    cbn [formula_wf]. rewrite eap_selected_language, eap_tree_step_language by reflexivity.
    reflexivity.
Qed.

Definition eap_fork_arithmetic (a b c : N) : Prop :=
  exists na nb, na <= a /\ nb <= b /\ (2 ^ na <= a < 2 ^ N.succ na) /\
    (2 ^ nb <= b < 2 ^ N.succ nb) /\ c + 2 ^ nb = (a + 2 * 2 ^ na) * 2 ^ nb + b.

Lemma eap_fork_arithmetic_denote rho a b c :
  formula_denote rho (eap_fork_formula a b c) <->
  eap_fork_arithmetic (term_denote rho a) (term_denote rho b) (term_denote rho c).
Proof. apply eap_fork_denote. Qed.

Lemma eap_fork_arithmetic_decreases a b c : eap_fork_arithmetic a b c -> a < c /\ b < c.
Proof.
  intros (na & nb & Hna & Hnb & Ha & Hb & Hc).
  pose proof (N.pow_nonzero 2 na ltac:(discriminate)).
  pose proof (N.pow_nonzero 2 nb ltac:(discriminate)). nia.
Qed.

Lemma eap_fork_arithmetic_trees a b c :
  eap_fork_arithmetic (word_code (tree_bits a)) (word_code (tree_bits b)) c <->
  c = word_code (tree_bits (Fork a b)).
Proof.
  set (rho := fun i => match i with O => word_code (tree_bits a)
    | S O => word_code (tree_bits b) | _ => c end).
  change (eap_fork_arithmetic (term_denote rho (Var 0)) (term_denote rho (Var 1))
    (term_denote rho (Var 2)) <-> term_denote rho (Var 2) = word_code (tree_bits (Fork a b))).
  rewrite <- eap_fork_arithmetic_denote. apply eap_fork_trees; reflexivity.
Qed.

Definition eap_tree_step (table c : N) : Prop :=
  (exists n, n <= c /\ c = word_code (tree_bits (Atom (N.to_nat n)))) \/
  (exists a b, a <= c /\ b <= c /\ eap_fork_arithmetic a b c /\
    bit_at table (N.to_nat a) = true /\ bit_at table (N.to_nat b) = true).

Local Ltac eap_tree_bound := repeat first
  [apply eap_atom_bounded | apply eap_fork_bounded | apply eap_selected_bounded
  | apply eap_tree_step_bounded | apply arithmetic_bounded_and
  | apply bounded_exists_bounded | apply bounded_forall_bounded
  | apply B_Imp | apply B_Not | apply B_Eq | apply B_Rel2].

Lemma eap_tree_step_denote rho table c :
  formula_denote rho (eap_tree_step_formula table c) <->
  eap_tree_step (term_denote rho table) (term_denote rho c).
Proof.
  unfold eap_tree_step_formula.
  rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec, bounded_exists_bounded, eap_atom_bounded).
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, eap_atom_bounded).
  setoid_rewrite eap_atom_correct.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eap_tree_bound).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_tree_bound].
  do 2 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    first [apply eap_fork_bounded | apply eap_selected_bounded |
      apply arithmetic_bounded_and; apply eap_selected_bounded])).
  setoid_rewrite eap_fork_arithmetic_denote. setoid_rewrite eap_selected_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_tree_step. split.
  - intros [H | [a [Ha [b [Hb H]]]]]; [left; exact H |].
    right. exists a, b. auto.
  - intros [H | [a [b [Ha [Hb H]]]]]; [left; exact H |].
    right. exists a. split; [exact Ha |]. exists b. auto.
Qed.

Lemma eap_tree_denote rho c :
  formula_denote rho (eap_tree_formula c) <->
  exists table, table <= 2 ^ N.succ (term_denote rho c) /\
    bit_at table (N.to_nat (term_denote rho c)) = true /\
    forall x, x <= term_denote rho c -> bit_at table (N.to_nat x) = true -> eap_tree_step table x.
Proof.
  unfold eap_tree_formula.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eap_tree_bound).
  setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    first [apply eap_selected_bounded | apply bounded_forall_bounded, B_Imp;
      [apply eap_selected_bounded | apply eap_tree_step_bounded]]).
  setoid_rewrite bounded_forall_denote.
  cbn [formula_denote term_denote exp2 succ arithmetic_fn1 extend_valuation].
  setoid_rewrite eap_selected_denote. setoid_rewrite eap_tree_step_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.

Theorem eap_tree_diagram_sound table cap :
  (forall x, x <= cap -> bit_at table (N.to_nat x) = true -> eap_tree_step table x) ->
  forall x, x <= cap -> bit_at table (N.to_nat x) = true ->
    exists t, x = word_code (tree_bits t).
Proof.
  intros Hclosed x. induction x as [x IH] using (well_founded_induction_type N.lt_wf_0).
  intros Hx Hsel. destruct (Hclosed x Hx Hsel) as [[n [Hn Hcode]] |
    [a [b [Ha [Hb [Hfork [Hsa Hsb]]]]]]].
  - exists (Atom (N.to_nat n)). exact Hcode.
  - destruct (eap_fork_arithmetic_decreases Hfork) as [Hal Hbl].
    destruct (IH a Hal ltac:(lia) Hsa) as [ta Hta].
    destruct (IH b Hbl ltac:(lia) Hsb) as [tb Htb].
    exists (Fork ta tb). rewrite Hta, Htb in Hfork. now apply eap_fork_arithmetic_trees in Hfork.
Qed.

Definition eap_treeb (c : N) : bool :=
  match c with N0 => false | Npos p => match decode_code p with Some _ => true | None => false end end.

Lemma eap_treeb_correct c : eap_treeb c = true <-> exists t, c = word_code (tree_bits t).
Proof.
  destruct c as [|p]; cbn [eap_treeb].
  - split; [discriminate | intros [t H]; discriminate].
  - destruct (decode_code p) as [t|] eqn:E.
    + split; [intro H; exists t; apply tree_code_decode_sound in E; now subst p | reflexivity].
    + split; [discriminate |]. intros [t H]. change (Npos p = Npos (tree_code t)) in H. inversion H; subst p.
      rewrite tree_code_roundtrip in E. discriminate.
Qed.

Theorem eap_tree_correct rho c :
  formula_denote rho (eap_tree_formula c) <-> eap_treeb (term_denote rho c) = true.
Proof.
  rewrite eap_tree_denote, eap_treeb_correct. split.
  - intros [table [_ [Hsel Hclosed]]]. eapply eap_tree_diagram_sound; eauto. reflexivity.
  - intros [t Ht]. destruct (eap_table_realizes (term_denote rho c) eap_treeb) as [table [Hbound Hbits]].
    exists table. split; [lia |]. split.
    + rewrite Hbits by reflexivity. apply eap_treeb_correct. exists t. exact Ht.
    + intros x Hx Hsel. rewrite Hbits in Hsel by exact Hx.
      apply eap_treeb_correct in Hsel as [u Hu].
      destruct u as [n|a b].
      * left. exists (N.of_nat n). rewrite Nat2N.id. split; [|exact Hu].
        rewrite Hu. rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, Nat2N.id.
        pose proof (tree_code_atom_bound (Atom n)) as H. exact (Nat.lt_le_incl _ _ H).
      * right. assert (Hfork : eap_fork_arithmetic (word_code (tree_bits a)) (word_code (tree_bits b)) x)
          by (apply eap_fork_arithmetic_trees; exact Hu).
        destruct (eap_fork_arithmetic_decreases Hfork) as [Ha Hb].
        exists (word_code (tree_bits a)), (word_code (tree_bits b)).
        split; [lia |]. split; [lia |]. split; [exact Hfork |]. split;
          rewrite Hbits by lia; apply eap_treeb_correct; eauto.
Qed.

Example eap_tree_template_delta0 : delta0b TEA (eap_tree_formula (Var 0)) = true.
Proof. reflexivity. Qed.
Example eap_tree_template_scoped : scoped 1 (eap_tree_formula (Var 0)) = true.
Proof. reflexivity. Qed.

Print Assumptions eap_tree_diagram_sound.
Print Assumptions eap_tree_correct.
Print Assumptions eap_tree_template_delta0.
Print Assumptions eap_tree_template_scoped.
