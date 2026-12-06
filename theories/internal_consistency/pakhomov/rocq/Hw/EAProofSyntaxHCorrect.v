(** Exact typed/H-language correspondence of the bounded syntax diagram.
    Open variables remain legal at every depth. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics EAProofSyntaxTable EAProofSyntaxPatterns
  EAProofSyntaxPatternSemantics EAProofSyntaxHConstructors EAProofSyntaxH.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_h_term_valid c :=
  exists t, term_wf TH t = true /\ c = word_code (tree_bits (enc_term t)).
Definition eap_h_formula_valid c :=
  exists p, formula_wf TH p = true /\ c = word_code (tree_bits (enc_formula p)).

Lemma eap_u_relation_correct p t c :
  eap_u_relation p (word_code (tree_bits t)) c <->
  c = word_code (tree_bits (eap_pattern_tree (fun _ => t) (fun _ => 0%nat) p)).
Proof. exact (@eap_pattern_relation_correct p (fun _ => t) (fun _ => 0%nat) c). Qed.
Lemma eap_b_relation_correct p t u c :
  eap_b_relation p (word_code (tree_bits t)) (word_code (tree_bits u)) c <->
  c = word_code (tree_bits (eap_pattern_tree
    (fun i => match i with O => t | _ => u end) (fun _ => 0%nat) p)).
Proof.
  rewrite <- (@eap_pattern_relation_correct p (fun i => match i with O => t | _ => u end)
    (fun _ => 0%nat) c).
  apply eap_pattern_relation_ext; intros [|i]; reflexivity.
Qed.

Theorem eap_h_diagram_sound terms formulas cap :
  (forall x, x <= cap -> bit_at terms (N.to_nat x) = true -> eap_h_term_step terms x) ->
  (forall x, x <= cap -> bit_at formulas (N.to_nat x) = true -> eap_h_formula_step terms formulas x) ->
  forall x, x <= cap ->
    (bit_at terms (N.to_nat x) = true -> eap_h_term_valid x) /\
    (bit_at formulas (N.to_nat x) = true -> eap_h_formula_valid x).
Proof.
  intros HT HF x. induction x as [x IH] using (well_founded_induction_type N.lt_wf_0).
  intro Hcap. split.
  - intro Hbit. destruct (HT x Hcap Hbit) as [(n & Hn & Hx) | (a & Ha & Hba & HR)].
    + exists (Var (N.to_nat n)). split; [reflexivity | exact Hx].
    + destruct (proj1 (IH a Ha ltac:(lia)) Hba) as (t & Ht & Hcode).
      rewrite Hcode, eap_u_relation_correct in HR. exists (vh t). split; [exact Ht | exact HR].
  - intro Hbit. destruct (HF x Hcap Hbit) as [Heq | [Hmem | [Himp | [Hnot | Hall]]]].
    + destruct Heq as (a & b & Ha & Hb & Hba & Hbb & HR).
      destruct (proj1 (IH a Ha ltac:(lia)) Hba) as (t & Ht & Hca).
      destruct (proj1 (IH b Hb ltac:(lia)) Hbb) as (u & Hu & Hcb).
      rewrite Hca, Hcb, eap_b_relation_correct in HR. exists (Eq t u).
      split; [cbn; now rewrite Ht, Hu | exact HR].
    + destruct Hmem as (a & b & Ha & Hb & Hba & Hbb & HR).
      destruct (proj1 (IH a Ha ltac:(lia)) Hba) as (t & Ht & Hca).
      destruct (proj1 (IH b Hb ltac:(lia)) Hbb) as (u & Hu & Hcb).
      rewrite Hca, Hcb, eap_b_relation_correct in HR. exists (mem t u).
      split; [cbn; now rewrite Ht, Hu | exact HR].
    + destruct Himp as (a & b & Ha & Hb & Hba & Hbb & HR).
      destruct (proj2 (IH a Ha ltac:(lia)) Hba) as (p & Hp & Hca).
      destruct (proj2 (IH b Hb ltac:(lia)) Hbb) as (q & Hq & Hcb).
      rewrite Hca, Hcb, eap_b_relation_correct in HR. exists (Imp p q).
      split; [cbn; now rewrite Hp, Hq | exact HR].
    + destruct Hnot as (a & Ha & Hba & HR).
      destruct (proj2 (IH a Ha ltac:(lia)) Hba) as (p & Hp & Hca).
      rewrite Hca, eap_u_relation_correct in HR. exists (Not p). split; [exact Hp | exact HR].
    + destruct Hall as (a & Ha & Hba & HR).
      destruct (proj2 (IH a Ha ltac:(lia)) Hba) as (p & Hp & Hca).
      rewrite Hca, eap_u_relation_correct in HR. exists (All p). split; [exact Hp | exact HR].
Qed.

Definition eap_h_termb (c : N) : bool :=
  match c with N0 => false | Npos p =>
    match decode_code p with None => false | Some u =>
      match dec_term u with None => false | Some t =>
        term_wf TH t && N.eqb c (word_code (tree_bits (enc_term t))) end end end.
Definition eap_h_formulab (c : N) : bool :=
  match c with N0 => false | Npos p =>
    match decode_code p with None => false | Some u =>
      match dec_formula u with None => false | Some t =>
        formula_wf TH t && N.eqb c (word_code (tree_bits (enc_formula t))) end end end.

Lemma eap_h_termb_correct c : eap_h_termb c = true <-> eap_h_term_valid c.
Proof.
  split.
  - destruct c as [|p]; [discriminate |]. unfold eap_h_termb.
    destruct (decode_code p) as [u|]; [|discriminate].
    destruct (dec_term u) as [t|]; [|discriminate].
    rewrite andb_true_iff, N.eqb_eq. intro H. exists t. exact H.
  - intros (t & Ht & Hc). subst c. unfold eap_h_termb.
    change (match decode_code (tree_code (enc_term t)) with
      | Some u => match dec_term u with
        | Some t' => term_wf TH t' && N.eqb (word_code (tree_bits (enc_term t)))
            (word_code (tree_bits (enc_term t'))) | None => false end | None => false end = true).
    rewrite tree_code_roundtrip, term_decode_encode, Ht, N.eqb_refl. reflexivity.
Qed.
Lemma eap_h_formulab_correct c : eap_h_formulab c = true <-> eap_h_formula_valid c.
Proof.
  split.
  - destruct c as [|p]; [discriminate |]. unfold eap_h_formulab.
    destruct (decode_code p) as [u|]; [|discriminate].
    destruct (dec_formula u) as [t|]; [|discriminate].
    rewrite andb_true_iff, N.eqb_eq. intro H. exists t. exact H.
  - intros (t & Ht & Hc). subst c. unfold eap_h_formulab.
    change (match decode_code (tree_code (enc_formula t)) with
      | Some u => match dec_formula u with
        | Some t' => formula_wf TH t' && N.eqb (word_code (tree_bits (enc_formula t)))
            (word_code (tree_bits (enc_formula t'))) | None => false end | None => false end = true).
    rewrite tree_code_roundtrip, formula_decode_encode, Ht, N.eqb_refl. reflexivity.
Qed.

Lemma eap_h_term_step_complete table cap :
  (forall x, x <= cap -> eap_h_term_valid x -> bit_at table (N.to_nat x) = true) ->
  forall c, c <= cap -> eap_h_term_valid c -> eap_h_term_step table c.
Proof.
  intros Hbits c Hcap (t & Ht & Hc). subst c.
  destruct t as [n|f|f t|f t u]; cbn [term_wf fn0_ok fn1_ok fn2_ok] in Ht; try discriminate.
  - left. exists (N.of_nat n). rewrite Nat2N.id. split; [|reflexivity].
    rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, Nat2N.id.
    pose proof (tree_code_atom_bound (enc_term (Var n))) as H.
    cbn [enc_term tree_max_atom Nat.max] in H.
    change (n <= Pos.to_nat (tree_code (Fork (Atom 0) (Atom n))))%nat. lia.
  - apply andb_true_iff in Ht as [Hf Ht]. apply Nat.eqb_eq in Hf. subst f.
    right. exists (word_code (tree_bits (enc_term t))).
    pose proof (eap_vh_code_bound t) as Hb. split; [exact Hb |]. split.
    + apply Hbits; [eapply N.le_trans; [apply N.lt_le_incl; exact Hb | exact Hcap] | exists t; auto].
    + apply eap_u_relation_correct. reflexivity.
Qed.

Lemma eap_h_formula_step_complete terms formulas cap :
  (forall x, x <= cap -> eap_h_term_valid x -> bit_at terms (N.to_nat x) = true) ->
  (forall x, x <= cap -> eap_h_formula_valid x -> bit_at formulas (N.to_nat x) = true) ->
  forall c, c <= cap -> eap_h_formula_valid c -> eap_h_formula_step terms formulas c.
Proof.
  intros HT HF c Hcap (p & Hp & Hc). subst c.
  destruct p as [t u|r t|r t u|r t u v|p q|p|p];
    cbn [formula_wf rel1_ok rel2_ok rel3_ok] in Hp; try discriminate.
  - apply andb_true_iff in Hp as [Ht Hu]. left.
    exists (word_code (tree_bits (enc_term t))), (word_code (tree_bits (enc_term u))).
    destruct (eap_eq_code_bounds t u) as [Ha Hb]. split; [exact Ha |]. split; [exact Hb |].
    split; [apply HT; [eapply N.le_trans; [apply N.lt_le_incl; exact Ha | exact Hcap] | exists t; auto] |].
    split; [apply HT; [eapply N.le_trans; [apply N.lt_le_incl; exact Hb | exact Hcap] | exists u; auto] |]. apply eap_b_relation_correct. reflexivity.
  - apply andb_true_iff in Hp as [Hr Hu]. apply andb_true_iff in Hr as [Hr Ht].
    apply Nat.eqb_eq in Hr. subst r. right; left.
    exists (word_code (tree_bits (enc_term t))), (word_code (tree_bits (enc_term u))).
    destruct (eap_mem_code_bounds t u) as [Ha Hb]. split; [exact Ha |]. split; [exact Hb |].
    split; [apply HT; [eapply N.le_trans; [apply N.lt_le_incl; exact Ha | exact Hcap] | exists t; auto] |].
    split; [apply HT; [eapply N.le_trans; [apply N.lt_le_incl; exact Hb | exact Hcap] | exists u; auto] |]. apply eap_b_relation_correct. reflexivity.
  - apply andb_true_iff in Hp as [Hp Hq]. right; right; left.
    exists (word_code (tree_bits (enc_formula p))), (word_code (tree_bits (enc_formula q))).
    destruct (eap_imp_code_bounds p q) as [Ha Hb]. split; [exact Ha |]. split; [exact Hb |].
    split; [apply HF; [lia | exists p; auto] |].
    split; [apply HF; [lia | exists q; auto] |]. apply eap_b_relation_correct. reflexivity.
  - right; right; right; left. exists (word_code (tree_bits (enc_formula p))).
    pose proof (eap_not_code_bound p) as Hb. split; [exact Hb |].
    split; [apply HF; [lia | exists p; auto] |]. apply eap_u_relation_correct. reflexivity.
  - right; right; right; right. exists (word_code (tree_bits (enc_formula p))).
    pose proof (eap_all_code_bound p) as Hb. split; [exact Hb |].
    split; [apply HF; [lia | exists p; auto] |]. apply eap_u_relation_correct. reflexivity.
Qed.

Theorem eap_h_diagram_complete cap :
  exists terms formulas,
    terms <= 2 ^ N.succ cap /\ formulas <= 2 ^ N.succ cap /\
    (forall x, x <= cap -> bit_at terms (N.to_nat x) = true <-> eap_h_term_valid x) /\
    (forall x, x <= cap -> bit_at formulas (N.to_nat x) = true <-> eap_h_formula_valid x) /\
    (forall x, x <= cap -> bit_at terms (N.to_nat x) = true -> eap_h_term_step terms x) /\
    (forall x, x <= cap -> bit_at formulas (N.to_nat x) = true -> eap_h_formula_step terms formulas x).
Proof.
  destruct (eap_table_realizes cap eap_h_termb) as [terms [HT Hterms]].
  destruct (eap_table_realizes cap eap_h_formulab) as [formulas [HF Hformulas]].
  assert (HTc : forall x, x <= cap -> bit_at terms (N.to_nat x) = true <-> eap_h_term_valid x).
  { intros x Hx. rewrite Hterms by exact Hx. apply eap_h_termb_correct. }
  assert (HFc : forall x, x <= cap -> bit_at formulas (N.to_nat x) = true <-> eap_h_formula_valid x).
  { intros x Hx. rewrite Hformulas by exact Hx. apply eap_h_formulab_correct. }
  exists terms, formulas. split; [lia |]. split; [lia |]. split; [exact HTc |]. split; [exact HFc |]. split.
  - intros x Hx Hbit. apply eap_h_term_step_complete with cap; auto.
    + intros y Hy. apply HTc, Hy.
    + now apply HTc.
  - intros x Hx Hbit. apply eap_h_formula_step_complete with cap; auto.
    + intros y Hy. apply HTc, Hy.
    + intros y Hy. apply HFc, Hy.
    + now apply HFc.
Qed.

Theorem eap_h_term_correct rho c :
  formula_denote rho (eap_h_term_graph c) <->
  exists t, term_wf TH t = true /\ term_denote rho c = word_code (tree_bits (enc_term t)).
Proof.
  unfold eap_h_term_graph. rewrite eap_h_diagram_denote. split.
  - intros (terms & formulas & HT & HF & Hroot & Hterm & Hformula).
    exact (proj1 (@eap_h_diagram_sound terms formulas (term_denote rho c) Hterm Hformula
      (term_denote rho c) (N.le_refl _)) Hroot).
  - intro Hvalid. destruct (eap_h_diagram_complete (term_denote rho c)) as
      (terms & formulas & HT & HF & Hterms & Hformulas & Hterm & Hformula).
    exists terms, formulas. split; [exact HT |]. split; [exact HF |].
    split; [apply Hterms; [reflexivity | exact Hvalid] | auto].
Qed.
Theorem eap_h_formula_correct rho c :
  formula_denote rho (eap_h_formula_graph c) <->
  exists p, formula_wf TH p = true /\ term_denote rho c = word_code (tree_bits (enc_formula p)).
Proof.
  unfold eap_h_formula_graph. rewrite eap_h_diagram_denote. split.
  - intros (terms & formulas & HT & HF & Hroot & Hterm & Hformula).
    exact (proj2 (@eap_h_diagram_sound terms formulas (term_denote rho c) Hterm Hformula
      (term_denote rho c) (N.le_refl _)) Hroot).
  - intro Hvalid. destruct (eap_h_diagram_complete (term_denote rho c)) as
      (terms & formulas & HT & HF & Hterms & Hformulas & Hterm & Hformula).
    exists terms, formulas. split; [exact HT |]. split; [exact HF |].
    split; [apply Hformulas; [reflexivity | exact Hvalid] | auto].
Qed.

Print Assumptions eap_h_diagram_sound.
Print Assumptions eap_h_diagram_complete.
Print Assumptions eap_h_term_correct.
Print Assumptions eap_h_formula_correct.
