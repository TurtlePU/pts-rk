(** Exact binder-aware transformation, with the original source H-language
    guard and without any closedness assumption. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns EAProofSyntaxPatternSemantics EAProofSyntaxHConstructors
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables
  EAProofSyntaxTransformTerm EAProofSyntaxTransformTermCorrect EAProofSyntaxTransformFormula.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eapt_shape p : bool :=
  match p with Eq _ _ => true | Rel2 r _ _ => Nat.eqb r 0
  | Imp p q => eapt_shape p && eapt_shape q | Not p | All p => eapt_shape p | _ => false end.
Fixpoint eapt_map (sigma : N -> nat -> term) (d : N) (p : formula) : formula :=
  match p with
  | Eq a b => Eq (subst_term (sigma d) a) (subst_term (sigma d) b)
  | Rel1 r a => Rel1 r (subst_term (sigma d) a)
  | Rel2 r a b => Rel2 r (subst_term (sigma d) a) (subst_term (sigma d) b)
  | Rel3 r a b c => Rel3 r (subst_term (sigma d) a) (subst_term (sigma d) b) (subst_term (sigma d) c)
  | Imp p q => Imp (eapt_map sigma d p) (eapt_map sigma d q)
  | Not p => Not (eapt_map sigma d p)
  | All p => All (eapt_map sigma (N.succ d) p)
  end.
Definition eapt_formula_relation sigma d x y := exists p,
  eapt_shape p = true /\ x = eapt_formcode p /\ y = eapt_formcode (eapt_map sigma d p).

Lemma eapt_h_shape p : formula_wf TH p = true -> eapt_shape p = true.
Proof.
  induction p; cbn [formula_wf eapt_shape rel1_ok rel2_ok rel3_ok]; intro H;
    try reflexivity; try discriminate; try (apply IHp; exact H).
  - destruct n; [reflexivity|discriminate].
  - apply andb_true_iff in H as [Hp Hq]. now rewrite IHp1, IHp2.
Qed.

Lemma eapt_formcode_injective p q : eapt_formcode p = eapt_formcode q -> p = q.
Proof. intro H. apply enc_formula_injective, tree_code_injective.
  unfold eapt_formcode, word_code in H. now injection H. Qed.

Lemma eapt_pair_constructor_decrease tag a b c :
  eapt_prel (EAPFork (EAPFixed (Atom tag)) (EAPFork (EAPCode 0) (EAPCode 1))) a b 0 c ->
  a < c /\ b < c.
Proof.
  intro H. split.
  - refine (@eapt_code_hole_strict 0 (EAPFixed (Atom tag)) (EAPFork (EAPCode 0) (EAPCode 1))
      (fun i => match i with O => a | _ => b end) (fun _ => 0) c _ H).
    right. apply EAPTHoleLeft, EAPTHole.
  - refine (@eapt_code_hole_strict 1 (EAPFixed (Atom tag)) (EAPFork (EAPCode 0) (EAPCode 1))
      (fun i => match i with O => a | _ => b end) (fun _ => 0) c _ H).
    right. apply EAPTHoleRight, EAPTHole.
Qed.
Lemma eapt_mem_decrease a b c : eapt_prel eap_mem_pattern a b 0 c -> a < c /\ b < c.
Proof.
  intro H. split.
  - refine (@eapt_code_hole_strict 0 (EAPFixed (Atom 2))
      (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)))
      (fun i => match i with O => a | _ => b end) (fun _ => 0) c _ H).
    right. apply EAPTHoleRight, EAPTHoleLeft, EAPTHole.
  - refine (@eapt_code_hole_strict 1 (EAPFixed (Atom 2))
      (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)))
      (fun i => match i with O => a | _ => b end) (fun _ => 0) c _ H).
    right. apply EAPTHoleRight, EAPTHoleRight, EAPTHole.
Qed.
Lemma eapt_unary_constructor_decrease tag a c :
  eapt_prel (EAPFork (EAPFixed (Atom tag)) (EAPCode 0)) a 0 0 c -> a < c.
Proof. apply (@eapt_code_hole_strict 0); right; apply EAPTHole. Qed.

Lemma eapt_not_relation a c p : a = eapt_formcode p ->
  (eapt_prel eap_not_pattern a 0 0 c <-> c = eapt_formcode (Not p)).
Proof.
  intro H; subst a. change (eapt_prel eap_not_pattern (eapt_formcode p)
    (word_code (tree_bits (Atom 0))) 0 c <-> c = eapt_formcode (Not p)).
  apply eapt_prel_typed.
Qed.
Lemma eapt_all_relation a c p : a = eapt_formcode p ->
  (eapt_prel eap_all_pattern a 0 0 c <-> c = eapt_formcode (All p)).
Proof.
  intro H; subst a. change (eapt_prel eap_all_pattern (eapt_formcode p)
    (word_code (tree_bits (Atom 0))) 0 c <-> c = eapt_formcode (All p)).
  apply eapt_prel_typed.
Qed.

Lemma eapt_term_numeric_correct R r d sigma x y :
  (forall n o, eapt_variable R r d n o <-> o = eapt_termcode (sigma (N.to_nat n))) ->
  (eapt_term_diagram R r d x y <-> eapt_term_relation sigma x y).
Proof.
  intro HV. split.
  - intros [table [_ [Hroot HC]]]. eapply eapt_term_diagram_sound;
      [exact HV|exact HC|lia|lia|exact Hroot].
  - intro Hrel. destruct (eapt_table2_realizes (x+y) (eapt_termb sigma)) as [table [Hcap HT]].
    exists table. split; [lia|]. split.
    + rewrite HT by lia. now apply eapt_termb_correct.
    + intros a b Ha Hb Hsel. rewrite HT in Hsel by assumption.
      apply (@eapt_term_step_complete R r d sigma table (x+y) HV).
      * intros u v Hu Hv Huv. rewrite HT by assumption. now apply eapt_termb_correct.
      * exact Ha.
      * exact Hb.
      * now apply eapt_termb_correct in Hsel.
Qed.

Theorem eapt_formula_diagram_sound R r sigma table C :
  (forall d n o, eapt_variable R r d n o <-> o = eapt_termcode (sigma d (N.to_nat n))) ->
  (forall d x y, d <= C -> x <= C -> y <= C ->
    bit_at table (N.to_nat (eapt_triple C d x y)) = true -> eapt_formula_step R r d table C x y) ->
  forall x d y, d <= C -> x <= C -> y <= C ->
    bit_at table (N.to_nat (eapt_triple C d x y)) = true -> eapt_formula_relation sigma d x y.
Proof.
  intros HV HC x. induction x as [x IH] using (well_founded_induction_type N.lt_wf_0).
  intros d y Hd Hx Hy Hsel. destruct (HC d x y Hd Hx Hy Hsel) as [Heq|[Hmem|[Himp|[Hnot|Hall]]]].
  - destruct Heq as (a & Ha & b & Hb & u & Hu & v & Hv & Hsrc & Hout & Hab & Huv).
    apply (proj1 (eapt_term_numeric_correct R r d (sigma d) a b (HV d))) in Hab as [t [Hat Hbt]].
    apply (proj1 (eapt_term_numeric_correct R r d (sigma d) u v (HV d))) in Huv as [s [Hus Hvs]].
    rewrite Hat, Hus in Hsrc. unfold eapt_termcode in Hsrc. apply eapt_prel_typed in Hsrc.
    rewrite Hbt, Hvs in Hout. unfold eapt_termcode in Hout. apply eapt_prel_typed in Hout.
    exists (Eq t s). auto.
  - destruct Hmem as (a & Ha & b & Hb & u & Hu & v & Hv & Hsrc & Hout & Hab & Huv).
    apply (proj1 (eapt_term_numeric_correct R r d (sigma d) a b (HV d))) in Hab as [t [Hat Hbt]].
    apply (proj1 (eapt_term_numeric_correct R r d (sigma d) u v (HV d))) in Huv as [s [Hus Hvs]].
    rewrite Hat, Hus in Hsrc. unfold eapt_termcode in Hsrc. apply eapt_prel_typed in Hsrc.
    rewrite Hbt, Hvs in Hout. unfold eapt_termcode in Hout. apply eapt_prel_typed in Hout.
    exists (mem t s). auto.
  - destruct Himp as (a & Ha & b & Hb & u & Hu & v & Hv & Hsrc & Hout & Hab & Huv).
    destruct (eapt_pair_constructor_decrease Hsrc) as [Hax Hux].
    destruct (IH a Hax d b Hd Ha Hb Hab) as [p [Hp [Hap Hbp]]],
      (IH u Hux d v Hd Hu Hv Huv) as [q [Hq [Huq Hvq]]].
    rewrite Hap, Huq in Hsrc. unfold eapt_formcode in Hsrc. apply eapt_prel_typed in Hsrc.
    rewrite Hbp, Hvq in Hout. unfold eapt_formcode in Hout. apply eapt_prel_typed in Hout.
    exists (Imp p q). split; [cbn; now rewrite Hp,Hq|auto].
  - destruct Hnot as (a & Ha & b & Hb & Hsrc & Hout & Hdepth & Hab).
    destruct (IH a (eapt_unary_constructor_decrease Hsrc) d b Hd Ha Hb Hab) as [p [Hp [Hap Hbp]]].
    apply (proj1 (eapt_not_relation x Hap)) in Hsrc. apply (proj1 (eapt_not_relation y Hbp)) in Hout.
    exists (Not p). auto.
  - destruct Hall as (a & Ha & b & Hb & Hsrc & Hout & Hdepth & Hab).
    destruct (IH a (eapt_unary_constructor_decrease Hsrc) (N.succ d) b Hdepth Ha Hb Hab)
      as [p [Hp [Hap Hbp]]].
    apply (proj1 (eapt_all_relation x Hap)) in Hsrc. apply (proj1 (eapt_all_relation y Hbp)) in Hout.
    exists (All p). auto.
Qed.

Definition eapt_formb sigma C d (x y : N) :=
  (d+x <=? C) && match x with N0 => false | Npos p =>
    match decode_code p with None => false | Some tree =>
      match dec_formula tree with None => false | Some q =>
        eapt_shape q && N.eqb x (eapt_formcode q) && N.eqb y (eapt_formcode (eapt_map sigma d q)) end end end.

Lemma eapt_formb_correct sigma C d x y : eapt_formb sigma C d x y = true <->
  d+x <= C /\ eapt_formula_relation sigma d x y.
Proof.
  unfold eapt_formb. rewrite andb_true_iff, N.leb_le. apply and_iff_compat_l. split.
  - destruct x as [|p]; [discriminate|]. destruct (decode_code p) as [tree|]; [|discriminate].
    destruct (dec_formula tree) as [q|]; [|discriminate].
    rewrite !andb_true_iff, !N.eqb_eq. intros [[Hq Hx] Hy]. exists q. auto.
  - intros [p [Hp [Hx Hy]]]. subst x y.
    change (match decode_code (tree_code (enc_formula p)) with None => false | Some tree =>
      match dec_formula tree with None => false | Some q =>
        eapt_shape q && N.eqb (eapt_formcode p) (eapt_formcode q) &&
          N.eqb (eapt_formcode (eapt_map sigma d p)) (eapt_formcode (eapt_map sigma d q)) end end = true).
    now rewrite tree_code_roundtrip, formula_decode_encode, Hp, !N.eqb_refl.
Qed.

Lemma eapt_formula_step_complete R r sigma table C :
  (forall d n o, eapt_variable R r d n o <-> o = eapt_termcode (sigma d (N.to_nat n))) ->
  (forall d x y, d+x <= C -> y <= C -> eapt_formula_relation sigma d x y ->
    bit_at table (N.to_nat (eapt_triple C d x y)) = true) ->
  forall d x y, d+x <= C -> y <= C -> eapt_formula_relation sigma d x y ->
    eapt_formula_step R r d table C x y.
Proof.
  intros HV HB d x y Hscope Hy [p [Hp [Hx Hout]]]. subst x y.
  destruct p as [t u|j t|j t u|j t u v|p q|p|p]; cbn [eapt_shape] in Hp; try discriminate.
  - left. destruct (eap_eq_code_bounds t u) as [Htx Hux],
      (eap_eq_code_bounds (subst_term (sigma d) t) (subst_term (sigma d) u)) as [Hty Huy].
    change (eapt_formcode (Eq (subst_term (sigma d) t) (subst_term (sigma d) u)) <= C) in Hy.
    exists (eapt_termcode t). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode (subst_term (sigma d) t)). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode u). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode (subst_term (sigma d) u)). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    split; [apply eapt_prel_typed; reflexivity|]. split; [apply eapt_prel_typed; reflexivity|]. split.
    + apply (proj2 (eapt_term_numeric_correct R r d (sigma d) _ _ (HV d))). now exists t.
    + apply (proj2 (eapt_term_numeric_correct R r d (sigma d) _ _ (HV d))). now exists u.
  - apply Nat.eqb_eq in Hp. subst j. right; left.
    change (d + eapt_formcode (mem t u) <= C) in Hscope.
    destruct (eap_mem_code_bounds t u) as [Htx Hux],
      (eap_mem_code_bounds (subst_term (sigma d) t) (subst_term (sigma d) u)) as [Hty Huy].
    change (eapt_formcode (mem (subst_term (sigma d) t) (subst_term (sigma d) u)) <= C) in Hy.
    exists (eapt_termcode t). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode (subst_term (sigma d) t)). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode u). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    exists (eapt_termcode (subst_term (sigma d) u)). split; [unfold eapt_termcode,eapt_formcode in *; lia|].
    split; [apply eapt_prel_typed; reflexivity|]. split; [apply eapt_prel_typed; reflexivity|]. split.
    + apply (proj2 (eapt_term_numeric_correct R r d (sigma d) _ _ (HV d))). now exists t.
    + apply (proj2 (eapt_term_numeric_correct R r d (sigma d) _ _ (HV d))). now exists u.
  - apply andb_true_iff in Hp as [Hp Hq]. right; right; left.
    destruct (eap_imp_code_bounds p q) as [Hpx Hqx],
      (eap_imp_code_bounds (eapt_map sigma d p) (eapt_map sigma d q)) as [Hpy Hqy].
    cbn [eapt_map] in Hy.
    exists (eapt_formcode p). split; [unfold eapt_formcode in *; lia|].
    exists (eapt_formcode (eapt_map sigma d p)). split; [unfold eapt_formcode in *; lia|].
    exists (eapt_formcode q). split; [unfold eapt_formcode in *; lia|].
    exists (eapt_formcode (eapt_map sigma d q)). split; [unfold eapt_formcode in *; lia|].
    split; [apply eapt_prel_typed; reflexivity|]. split; [apply eapt_prel_typed; reflexivity|]. split.
    + apply HB; [unfold eapt_formcode in *; lia|unfold eapt_formcode in *; lia|]. exists p. auto.
    + apply HB; [unfold eapt_formcode in *; lia|unfold eapt_formcode in *; lia|]. exists q. auto.
  - right; right; right; left. pose proof (eap_not_code_bound p) as Hpx.
    pose proof (eap_not_code_bound (eapt_map sigma d p)) as Hpy. cbn [eapt_map] in Hy.
    exists (eapt_formcode p). split; [unfold eapt_formcode in *; lia|].
    exists (eapt_formcode (eapt_map sigma d p)). split; [unfold eapt_formcode in *; lia|].
    split; [apply (proj2 (eapt_not_relation _ eq_refl)); reflexivity|].
    split; [apply (proj2 (eapt_not_relation _ eq_refl)); reflexivity|]. split; [cbn; lia|].
    cbn [eapt_next_value]. apply HB; [unfold eapt_formcode in *; lia|unfold eapt_formcode in *; lia|]. exists p. auto.
  - right; right; right; right. pose proof (eap_all_code_bound p) as Hpx.
    pose proof (eap_all_code_bound (eapt_map sigma (N.succ d) p)) as Hpy. cbn [eapt_map] in Hy.
    exists (eapt_formcode p). split; [unfold eapt_formcode in *; lia|].
    exists (eapt_formcode (eapt_map sigma (N.succ d) p)). split; [unfold eapt_formcode in *; lia|].
    split; [apply (proj2 (eapt_all_relation _ eq_refl)); reflexivity|].
    split; [apply (proj2 (eapt_all_relation _ eq_refl)); reflexivity|]. split.
    + cbn [eapt_next_value]. unfold eapt_formcode in *. lia.
    + cbn [eapt_next_value]. apply HB; [unfold eapt_formcode in *; lia|unfold eapt_formcode in *; lia|]. exists p. auto.
Qed.

Theorem eapt_formula_numeric_correct R r sigma d x y :
  (forall d n o, eapt_variable R r d n o <-> o = eapt_termcode (sigma d (N.to_nat n))) ->
  (eapt_formula_diagram R r d x y <-> eapt_formula_relation sigma d x y).
Proof.
  intro HV. split.
  - intros [table [_ [Hroot HC]]]. eapply eapt_formula_diagram_sound;
      [exact HV|exact HC|lia|lia|lia|exact Hroot].
  - intro Hrel. pose (C := d+x+y).
    destruct (eapt_table3_realizes C (eapt_formb sigma C)) as [table [Hcap HT]].
    unfold C in Hcap. exists table. split; [lia|]. split.
    + rewrite HT by (unfold C; lia). apply eapt_formb_correct. split; [unfold C; lia|exact Hrel].
    + intros k a b Hk Ha Hb Hsel. rewrite HT in Hsel by assumption.
      apply eapt_formb_correct in Hsel as [Hscope Hrel'].
      apply (@eapt_formula_step_complete R r sigma table C HV).
      * intros j u v Hju Hv Huv. rewrite HT by lia. apply eapt_formb_correct. auto.
      * exact Hscope.
      * exact Hb.
      * exact Hrel'.
Qed.

Theorem eapt_formula_graph_correct rho R r d x y sigma : bounded R ->
  (forall k n o, eapt_variable R (term_denote rho r) k n o <-> o = eapt_termcode (sigma k (N.to_nat n))) ->
  (formula_denote rho (eapt_formula_graph R r d x y) <-> exists p,
    formula_wf TH p = true /\ term_denote rho x = eapt_formcode p /\
    term_denote rho y = eapt_formcode (eapt_map sigma (term_denote rho d) p)).
Proof.
  intros HR HV. unfold eapt_formula_graph. rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eap_h_diagram_bounded|apply eapt_formula_diagram_bounded, HR]).
  rewrite eap_h_formula_correct, eapt_formula_diagram_denote by exact HR.
  rewrite (eapt_formula_numeric_correct R (term_denote rho r) sigma (term_denote rho d)
    (term_denote rho x) (term_denote rho y) HV). split.
  - intros [[q [Hq Hcq]] [p [Hp [Hcp Hout]]]].
    assert (p=q) by (apply eapt_formcode_injective; rewrite <- Hcp; exact Hcq).
    subst p. exists q. auto.
  - intros [p [Hp [Hcp Hout]]]. split.
    + exists p. auto.
    + exists p. split; [now apply eapt_h_shape|auto].
Qed.

Print Assumptions eapt_formula_diagram_sound.
Print Assumptions eapt_formula_graph_correct.
