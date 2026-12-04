(** Exact standard-N adequacy of the raw term transformation diagram.  This
    theorem validates both its source grammar and the literal transformed AST. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_term_relation sigma x y := exists t,
  x = eapt_termcode t /\ y = eapt_termcode (subst_term sigma t).
Definition eapt_termb sigma (x y : N) : bool :=
  match x with N0 => false | Npos p =>
    match decode_code p with None => false | Some tree =>
      match dec_term tree with None => false | Some t =>
        N.eqb x (eapt_termcode t) && N.eqb y (eapt_termcode (subst_term sigma t)) end end end.

Lemma eapt_termb_correct sigma x y : eapt_termb sigma x y = true <-> eapt_term_relation sigma x y.
Proof.
  split.
  - destruct x as [|p]; [discriminate|]. unfold eapt_termb.
    destruct (decode_code p) as [tree|]; [|discriminate].
    destruct (dec_term tree) as [t|]; [|discriminate].
    rewrite andb_true_iff, !N.eqb_eq. intro H. now exists t.
  - intros [t [Hx Hy]]. subst x y. unfold eapt_termb, eapt_termcode.
    change (match decode_code (tree_code (enc_term t)) with
      | None => false | Some tree => match dec_term tree with
        | None => false | Some u =>
          N.eqb (word_code (tree_bits (enc_term t))) (word_code (tree_bits (enc_term u))) &&
          N.eqb (word_code (tree_bits (enc_term (subst_term sigma t))))
            (word_code (tree_bits (enc_term (subst_term sigma u)))) end end = true).
    now rewrite tree_code_roundtrip, term_decode_encode, !N.eqb_refl.
Qed.

Lemma eapt_term_atom_bound t k : (k <= tree_max_atom (enc_term t))%nat -> N.of_nat k < eapt_termcode t.
Proof.
  intro H. rewrite <- N.compare_lt_iff, N2Nat.inj_compare, Nat.compare_lt_iff, Nat2N.id.
  change (k < Pos.to_nat (tree_code (enc_term t)))%nat.
  pose proof (tree_code_atom_bound (enc_term t)). lia.
Qed.
Lemma eapt_fn1_code_bound f t : eapt_termcode t < eapt_termcode (Fn1 f t).
Proof. apply eap_subtree_right_strict, EAPSubRight, EAPSubSelf. Qed.
Lemma eapt_fn2_code_bounds f t u :
  eapt_termcode t < eapt_termcode (Fn2 f t u) /\ eapt_termcode u < eapt_termcode (Fn2 f t u).
Proof. split; apply eap_subtree_right_strict, EAPSubRight;
  [apply EAPSubLeft|apply EAPSubRight]; apply EAPSubSelf. Qed.

Theorem eapt_term_diagram_sound R r d sigma table C :
  (forall n y, eapt_variable R r d n y <-> y = eapt_termcode (sigma (N.to_nat n))) ->
  (forall x y, x <= C -> y <= C -> bit_at table (N.to_nat (eapt_pair C x y)) = true ->
    eapt_term_step R r d table C x y) ->
  forall x y, x <= C -> y <= C -> bit_at table (N.to_nat (eapt_pair C x y)) = true ->
    eapt_term_relation sigma x y.
Proof.
  intros HV HC x. induction x as [x IH] using (well_founded_induction_type N.lt_wf_0).
  intros y Hx Hy Hsel. destruct (HC x y Hx Hy Hsel)
    as [Hvar|[Hconst|[Hunary|Hbinary]]].
  - destruct Hvar as [n [Hn [Hsrc Hout]]]. apply eapt_var_relation in Hsrc.
    exists (Var (N.to_nat n)). split; [exact Hsrc|]. exact (proj1 (HV n y) Hout).
  - destruct Hconst as [f [Hf [Hsrc Hout]]]. apply eapt_fn0_relation in Hsrc.
    exists (Fn0 (N.to_nat f)). split; [exact Hsrc|]. cbn [subst_term]. congruence.
  - destruct Hunary as (f & Hf & a & Ha & b & Hb & Hsrc & Hout & Hchild).
    destruct (IH a (eapt_fn1_decrease Hsrc) b Ha Hb Hchild) as [t [Hat Hbt]].
    apply (proj1 (eapt_fn1_relation f x Hat)) in Hsrc.
    apply (proj1 (eapt_fn1_relation f y Hbt)) in Hout.
    exists (Fn1 (N.to_nat f) t). auto.
  - destruct Hbinary as (f & Hf & a & Ha & b & Hb & u & Hu & v & Hv & Hsrc & Hout & Hab & Huv).
    destruct (eapt_fn2_decrease Hsrc) as [Hax Hux].
    destruct (IH a Hax b Ha Hb Hab) as [t [Hat Hbt]],
      (IH u Hux v Hu Hv Huv) as [s [Hus Hvs]].
    apply (proj1 (eapt_fn2_relation f x Hat Hus)) in Hsrc.
    apply (proj1 (eapt_fn2_relation f y Hbt Hvs)) in Hout.
    exists (Fn2 (N.to_nat f) t s). auto.
Qed.

Lemma eapt_term_step_complete R r d sigma table C :
  (forall n y, eapt_variable R r d n y <-> y = eapt_termcode (sigma (N.to_nat n))) ->
  (forall x y, x <= C -> y <= C -> eapt_term_relation sigma x y ->
    bit_at table (N.to_nat (eapt_pair C x y)) = true) ->
  forall x y, x <= C -> y <= C -> eapt_term_relation sigma x y ->
    eapt_term_step R r d table C x y.
Proof.
  intros HV HB x y Hx Hy [t [Ht Hu]]. subst x y. destruct t as [n|f|f t|f t u].
  - left. exists (N.of_nat n). split.
    + pose proof (@eapt_term_atom_bound (Var n) n ltac:(cbn [enc_term tree_max_atom]; lia)). lia.
    + split; [apply eapt_var_relation; now rewrite Nat2N.id|]. apply HV. now rewrite Nat2N.id.
  - right; left. exists (N.of_nat f). split.
    + pose proof (@eapt_term_atom_bound (Fn0 f) f ltac:(cbn [enc_term tree_max_atom]; lia)). lia.
    + split; [apply eapt_fn0_relation; now rewrite Nat2N.id|reflexivity].
  - right; right; left. exists (N.of_nat f). split.
    + pose proof (@eapt_term_atom_bound (Fn1 f t) f ltac:(cbn [enc_term tree_max_atom]; lia)). lia.
    + exists (eapt_termcode t). split; [pose proof (eapt_fn1_code_bound f t); lia|].
      exists (eapt_termcode (subst_term sigma t)). split.
      * pose proof (eapt_fn1_code_bound f (subst_term sigma t)). cbn [subst_term] in Hy. lia.
      * split.
        -- apply (proj2 (eapt_fn1_relation (N.of_nat f) _ eq_refl)). now rewrite Nat2N.id.
        -- split.
           ++ apply (proj2 (eapt_fn1_relation (N.of_nat f) _ eq_refl)). now rewrite Nat2N.id.
           ++ apply HB.
              ** pose proof (eapt_fn1_code_bound f t). lia.
              ** pose proof (eapt_fn1_code_bound f (subst_term sigma t)). cbn [subst_term] in Hy. lia.
              ** now exists t.
  - right; right; right. exists (N.of_nat f). split.
    + pose proof (@eapt_term_atom_bound (Fn2 f t u) f ltac:(cbn [enc_term tree_max_atom]; lia)). lia.
    + destruct (eapt_fn2_code_bounds f t u) as [Htx Hux].
      destruct (eapt_fn2_code_bounds f (subst_term sigma t) (subst_term sigma u)) as [Hty Huy].
      cbn [subst_term] in Hy.
      exists (eapt_termcode t). split; [lia|].
      exists (eapt_termcode (subst_term sigma t)). split; [lia|].
      exists (eapt_termcode u). split; [lia|].
      exists (eapt_termcode (subst_term sigma u)). split; [lia|]. split.
      * apply (proj2 (eapt_fn2_relation (N.of_nat f) _ eq_refl eq_refl)). now rewrite Nat2N.id.
      * split.
        -- apply (proj2 (eapt_fn2_relation (N.of_nat f) _ eq_refl eq_refl)). now rewrite Nat2N.id.
        -- split; apply HB; try lia; [now exists t|now exists u].
Qed.

Theorem eapt_term_graph_correct rho R r d x y sigma : bounded R ->
  (forall n o, eapt_variable R (term_denote rho r) (term_denote rho d) n o <->
    o = eapt_termcode (sigma (N.to_nat n))) ->
  (formula_denote rho (eapt_term_graph R r d x y) <->
    eapt_term_relation sigma (term_denote rho x) (term_denote rho y)).
Proof.
  intros HR HV. rewrite eapt_term_graph_denote by exact HR. split.
  - intros [table [_ [Hroot HC]]]. eapply eapt_term_diagram_sound; [exact HV|exact HC|lia|lia|exact Hroot].
  - intro Hrel. pose (C := term_denote rho x + term_denote rho y).
    destruct (eapt_table2_realizes C (eapt_termb sigma)) as [table [Hcap HT]].
    unfold C in Hcap.
    exists table. split; [lia|]. split.
    + rewrite HT by (unfold C; lia). now apply eapt_termb_correct.
    + intros a b Ha Hb Hsel. rewrite HT in Hsel by assumption.
      apply (@eapt_term_step_complete R (term_denote rho r) (term_denote rho d) sigma table C HV).
      * intros u v Hu Hv Huv. rewrite HT by assumption. now apply eapt_termb_correct.
      * exact Ha.
      * exact Hb.
      * now apply eapt_termb_correct in Hsel.
Qed.

Lemma eapt_termcode_injective t u : eapt_termcode t = eapt_termcode u -> t = u.
Proof. intro H. apply enc_term_injective, tree_code_injective.
  unfold eapt_termcode, word_code in H. now injection H. Qed.

Print Assumptions eapt_term_diagram_sound.
Print Assumptions eapt_term_graph_correct.
