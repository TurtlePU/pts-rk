(** Exact connectives and first-order H model laws for setoid semantics.
    Separation below is indexed by an actual H formula, never an arbitrary
    predicate on the carrier. Classical logic is an explicit argument. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HInterpretation RelationalInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics.
Unset Implicit Arguments.

Theorem hs_term_denote_lift M rho x t :
  hs_term_denote M (hs_extend M x rho) (ren_term S t) = hs_term_denote M rho t.
Proof. rewrite hs_term_denote_ren. reflexivity. Qed.

Lemma hss_denote_and M (classic : h_classical) rho p q :
  hs_formula_denote M rho (And p q) <->
  hs_formula_denote M rho p /\ hs_formula_denote M rho q.
Proof. unfold And. cbn. apply h_classical_and. exact classic. Qed.

Lemma hss_denote_or M (classic : h_classical) rho p q :
  hs_formula_denote M rho (Or p q) <->
  hs_formula_denote M rho p \/ hs_formula_denote M rho q.
Proof. unfold Or. cbn. apply h_classical_or. exact classic. Qed.

Lemma hss_denote_iff M (classic : h_classical) rho p q :
  hs_formula_denote M rho (Iff p q) <->
  (hs_formula_denote M rho p <-> hs_formula_denote M rho q).
Proof. unfold Iff. rewrite (hss_denote_and M classic). reflexivity. Qed.

Lemma hss_denote_ex M (classic : h_classical) rho p :
  hs_formula_denote M rho (Ex p) <->
  exists x, hs_formula_denote M (hs_extend M x rho) p.
Proof. unfold Ex. cbn. apply h_classical_exists. exact classic. Qed.

Lemma hss_denote_all M rho p :
  hs_formula_denote M rho (All p) <->
  forall x, hs_formula_denote M (hs_extend M x rho) p.
Proof. reflexivity. Qed.

Lemma hss_denote_imp M rho p q :
  hs_formula_denote M rho (Imp p q) <->
  (hs_formula_denote M rho p -> hs_formula_denote M rho q).
Proof. reflexivity. Qed.

Lemma hss_denote_not M rho p :
  hs_formula_denote M rho (Not p) <-> ~ hs_formula_denote M rho p.
Proof. reflexivity. Qed.

Lemma hss_denote_eq M rho a b :
  hs_formula_denote M rho (Eq a b) <-> hs_equality M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof. reflexivity. Qed.

Lemma hss_denote_mem M rho a b :
  hs_formula_denote M rho (mem a b) <->
  hs_membership M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof. reflexivity. Qed.

Definition hss_subset M a b := forall x, hs_membership M x a -> hs_membership M x b.
Definition hss_empty M a := forall x, ~ hs_membership M x a.
Definition hss_successor M a b :=
  forall x, hs_membership M x b <-> hs_equality M x a \/ hs_membership M x a.
Definition hss_transitive M a := forall z, hs_membership M z a -> hss_subset M z a.
Definition hss_pow M a p := forall z, hs_membership M z p <-> hss_subset M z a.
Definition hss_ordinal M a :=
  hss_transitive M a /\ forall z, hs_membership M z a -> hss_transitive M z.
Fixpoint hss_rank_margin M n a : Prop :=
  match n with 0 => hs_equality M a a
  | S k => exists b, hs_membership M a b /\ hss_rank_margin M k b end.

Theorem hss_subset_denote M rho a b :
  hs_formula_denote M rho (subset a b) <->
  hss_subset M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold subset, hss_subset. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite hss_denote_mem.
  cbn [hs_term_denote hs_extend]. setoid_rewrite hs_term_denote_lift. reflexivity.
Qed.

Theorem hss_empty_denote M rho a :
  hs_formula_denote M rho (empty a) <-> hss_empty M (hs_term_denote M rho a).
Proof.
  unfold empty, hss_empty. rewrite hss_denote_all.
  setoid_rewrite hss_denote_not. setoid_rewrite hss_denote_mem.
  cbn [hs_term_denote hs_extend]. setoid_rewrite hs_term_denote_lift. reflexivity.
Qed.

Theorem hss_successor_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (successor a b) <->
  hss_successor M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold successor, hss_successor. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend]. setoid_rewrite hs_term_denote_lift. reflexivity.
Qed.

Theorem hss_transitive_template_denote M rho :
  hs_formula_denote M rho h_transitive_template <-> hss_transitive M (rho 0).
Proof.
  unfold h_transitive_template, hss_transitive. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite hss_denote_mem.
  setoid_rewrite hss_subset_denote. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_ordinal_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_ordinal_template <-> hss_ordinal M (rho 0).
Proof.
  unfold h_ordinal_template, hss_ordinal. rewrite (hss_denote_and M classic).
  setoid_rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_transitive_template_denote.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_rank_margin_template_denote M (classic : h_classical) n rho :
  hs_formula_denote M rho (h_rank_margin_template n) <-> hss_rank_margin M n (rho 0).
Proof.
  revert rho. induction n as [|n IH]; intro rho.
  - reflexivity.
  - cbn [h_rank_margin_template hss_rank_margin].
    rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_and M classic).
    setoid_rewrite hss_denote_mem. setoid_rewrite IH.
    cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_instantiate1_denote M rho template a :
  hs_formula_denote M rho (instantiate1 template a) <->
  hs_formula_denote M (fun x => hs_term_denote M rho (slots1 a x)) template.
Proof. unfold instantiate1. apply hs_formula_denote_subst. Qed.

Theorem hss_ordinal_instance_denote M (classic : h_classical) rho a :
  hs_formula_denote M rho (instantiate1 h_ordinal_template a) <->
  hss_ordinal M (hs_term_denote M rho a).
Proof.
  rewrite hss_instantiate1_denote, (hss_ordinal_template_denote M classic).
  cbn [slots1 hs_term_denote]. reflexivity.
Qed.

Theorem hss_rank_margin_instance_denote M (classic : h_classical) n rho a :
  hs_formula_denote M rho (instantiate1 (h_rank_margin_template n) a) <->
  hss_rank_margin M n (hs_term_denote M rho a).
Proof.
  rewrite hss_instantiate1_denote, (hss_rank_margin_template_denote M classic).
  cbn [slots1 hs_term_denote]. reflexivity.
Qed.

Definition hss_nat M a := hss_ordinal M a /\ forall z,
  hs_membership M z a \/ hs_equality M z a ->
  (exists b, hss_ordinal M b /\ hss_successor M b z) \/ hss_empty M z.

Theorem hss_successor_ordinal_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_successor_ordinal_template <->
  exists b, hss_ordinal M b /\ hss_successor M b (rho 0).
Proof.
  unfold h_successor_ordinal_template. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hss_ordinal_template_denote M classic).
  setoid_rewrite (hss_successor_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_nat_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_nat_template <-> hss_nat M (rho 0).
Proof.
  unfold h_nat_template, hss_nat. rewrite (hss_denote_and M classic).
  rewrite (hss_ordinal_template_denote M classic), hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hss_successor_ordinal_template_denote M classic).
  setoid_rewrite hss_empty_denote. setoid_rewrite hss_denote_mem.
  setoid_rewrite hss_denote_eq. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_nat_minus_template_denote M (classic : h_classical) n rho :
  hs_formula_denote M rho (h_nat_minus_template n) <->
  hss_nat M (rho 0) /\ hss_rank_margin M n (rho 0).
Proof.
  unfold h_nat_minus_template. rewrite (hss_denote_and M classic).
  now rewrite (hss_nat_template_denote M classic), (hss_rank_margin_template_denote M classic).
Qed.

Theorem hs_model_membership_congruent M (classic : h_classical) : hs_model M ->
  forall a b c d, hs_equality M a b -> hs_equality M c d ->
    (hs_membership M a c <-> hs_membership M b d).
Proof.
  intros HM a b c d Hab Hcd.
  pose proof (HM (LRel2 0 (Var 0) (Var 1) (Var 2) (Var 3)) _ eq_refl
    (fun n => match n with 0 => a | 1 => b | 2 => c | _ => d end)) as H.
  cbn [hs_formula_denote hs_term_denote] in H.
  specialize (H Hab Hcd). now apply (proj1 (h_classical_and classic _ _)) in H.
Qed.

Theorem hs_model_equality_congruent M : hs_model M -> forall a b c d,
  hs_equality M a b -> hs_equality M c d ->
  (hs_equality M a c <-> hs_equality M b d).
Proof.
  intros HM a b c d Hab Hcd. split; intro H.
  - eapply hs_model_transitive; [exact HM| |exact Hcd].
    eapply hs_model_transitive; [exact HM| |exact H].
    now apply hs_model_symmetric.
  - eapply hs_model_transitive; [exact HM|exact Hab|].
    eapply hs_model_transitive; [exact HM|exact H|].
    now apply hs_model_symmetric.
Qed.

Theorem hs_term_denote_proper M : hs_model M -> forall rho tau t,
  (forall n, hs_equality M (rho n) (tau n)) ->
  hs_equality M (hs_term_denote M rho t) (hs_term_denote M tau t).
Proof.
  intros HM rho tau t H. induction t; cbn; try apply hs_model_reflexive; try exact HM.
  - apply H.
  - destruct n; cbn; [now apply hs_model_hierarchy_congruent|now apply hs_model_reflexive].
Qed.

Theorem hs_formula_denote_proper M (classic : h_classical) : hs_model M ->
  forall rho tau p, (forall n, hs_equality M (rho n) (tau n)) ->
  (hs_formula_denote M rho p <-> hs_formula_denote M tau p).
Proof.
  intros HM rho tau p. revert rho tau.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau H; cbn; try tauto.
  - apply hs_model_equality_congruent; [exact HM| |]; now apply hs_term_denote_proper.
  - destruct (Nat.eqb r 0); [|tauto]. apply hs_model_membership_congruent;
      [exact classic|exact HM| |]; now apply hs_term_denote_proper.
  - now rewrite (IHp rho tau H), (IHq rho tau H).
  - now rewrite (IHp rho tau H).
  - assert (He : forall x n, hs_equality M (hs_extend M x rho n) (hs_extend M x tau n)).
    { intros x [|n]; cbn; [now apply hs_model_reflexive|apply H]. }
    split; intros Hall x; apply (IHp _ _ (He x)); apply Hall.
Qed.

Theorem hss_extensionality_formula_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (extensionality_formula a b) <->
  (hs_equality M (hs_term_denote M rho a) (hs_term_denote M rho b) <->
    forall z, hs_membership M z (hs_term_denote M rho a) <->
      hs_membership M z (hs_term_denote M rho b)).
Proof.
  unfold extensionality_formula. rewrite (hss_denote_iff M classic).
  rewrite hss_denote_eq, hss_denote_all. setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend].
  now setoid_rewrite hs_term_denote_lift.
Qed.

Theorem hs_model_extensionality M (classic : h_classical) : hs_model M ->
  forall a b, hs_equality M a b <-> forall z, hs_membership M z a <-> hs_membership M z b.
Proof.
  intros HM a b. pose proof (HM (HExt (Var 0) (Var 1)) _ eq_refl
    (fun n => match n with 0 => a | _ => b end)) as H.
  now apply (proj1 (hss_extensionality_formula_denote M classic _ _ _)) in H.
Qed.

Theorem hss_hierarchy_formula_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (hierarchy_formula a b) <->
  (hs_membership M (hs_term_denote M rho b) (hs_hierarchy M (hs_term_denote M rho a)) <->
    exists z, hs_membership M z (hs_term_denote M rho a) /\
      hss_subset M (hs_term_denote M rho b) (hs_hierarchy M z)).
Proof.
  unfold hierarchy_formula. rewrite (hss_denote_iff M classic), hss_denote_mem.
  rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_subset_denote.
  cbn [hs_term_denote hs_extend vh]. now setoid_rewrite hs_term_denote_lift.
Qed.

Theorem hs_model_hierarchy M (classic : h_classical) : hs_model M ->
  forall a b, hs_membership M b (hs_hierarchy M a) <->
    exists z, hs_membership M z a /\ hss_subset M b (hs_hierarchy M z).
Proof.
  intros HM a b. pose proof (HM (HV (Var 0) (Var 1)) _ eq_refl
    (fun n => match n with 0 => a | _ => b end)) as H.
  now apply (proj1 (hss_hierarchy_formula_denote M classic _ _ _)) in H.
Qed.

Theorem hss_separation_formula_denote M (classic : h_classical) rho a p :
  hs_formula_denote M rho (separation_formula a p) <->
  exists y, forall z, hs_membership M z y <->
    hs_membership M z (hs_term_denote M rho a) /\ hs_formula_denote M (hs_extend M z rho) p.
Proof.
  unfold separation_formula. rewrite (hss_denote_ex M classic).
  setoid_rewrite hss_denote_all. setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite (hss_denote_and M classic). setoid_rewrite hss_denote_mem.
  setoid_rewrite hs_formula_denote_ren. setoid_rewrite hs_term_denote_ren.
  cbn [hs_term_denote].
  assert (E : forall y z, hs_formula_denote M
      (fun k => hs_extend M z (hs_extend M y rho) (up_ren S k)) p <->
      hs_formula_denote M (hs_extend M z rho) p).
  { intros y z. apply hs_formula_denote_ext. intros [|k]; reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem hs_model_separation M (classic : h_classical) : hs_model M ->
  forall a rho p, formula_wf TH p = true -> exists y, forall z,
    hs_membership M z y <-> hs_membership M z a /\ hs_formula_denote M (hs_extend M z rho) p.
Proof.
  intros HM a rho p Hp.
  assert (Hax : axiom_formula TH (HSep (Var 0) (ren (up_ren S) p)) =
    Some (separation_formula (Var 0) (ren (up_ren S) p))).
  { unfold axiom_formula, raw_axiom, guard. cbn [is_h].
    unfold separation_formula. cbn [formula_wf Ex Iff And mem term_wf rel2_ok].
    now rewrite !formula_wf_ren, Hp. }
  pose proof (HM _ _ Hax (hs_extend M a rho)) as H.
  apply (proj1 (hss_separation_formula_denote M classic _ _ _)) in H.
  destruct H as [y Hy]. exists y. intro z. specialize (Hy z).
  rewrite hs_formula_denote_ren in Hy.
  assert (E : hs_formula_denote M
      (fun k => hs_extend M z (hs_extend M a rho) (up_ren S k)) p <->
      hs_formula_denote M (hs_extend M z rho) p).
  { apply hs_formula_denote_ext. intros [|k]; reflexivity. }
  now rewrite E in Hy.
Qed.

Print Assumptions hss_nat_minus_template_denote.
Print Assumptions hs_formula_denote_proper.
Print Assumptions hs_model_hierarchy.
Print Assumptions hs_model_separation.

Theorem hss_successor_member M : hs_model M -> forall a b,
  hss_successor M a b -> hs_membership M a b.
Proof. intros HM a b H. apply H. left. now apply hs_model_reflexive. Qed.

Theorem hss_successor_unique M (classic : h_classical) : hs_model M -> forall a b c,
  hss_successor M a b -> hss_successor M a c -> hs_equality M b c.
Proof.
  intros HM a b c Hb Hc. apply (proj2 (hs_model_extensionality M classic HM b c)).
  intro z. specialize (Hb z). specialize (Hc z). tauto.
Qed.

Theorem hss_transitive_proper M (classic : h_classical) : hs_model M -> forall a b,
  hs_equality M a b -> hss_transitive M a -> hss_transitive M b.
Proof.
  intros HM a b E H z Hz t Ht. apply (proj1 (hs_model_membership_congruent M classic HM
    t t a b (hs_model_reflexive M HM t) E)).
  apply (H z); [|exact Ht]. apply (proj2 (hs_model_membership_congruent M classic HM
    z z a b (hs_model_reflexive M HM z) E)). exact Hz.
Qed.

Theorem hss_nat_member M (classic : h_classical) : hs_model M -> forall a b,
  hss_nat M a -> hs_membership M b a -> hss_nat M b.
Proof.
  intros HM a b [[Htrans Hmembers] Hcases] Hba. split.
  - split; [now apply Hmembers|]. intros z Hzb. apply Hmembers. now apply (Htrans b).
  - intros z [Hzb|E].
    + apply Hcases. left. now apply (Htrans b).
    + apply Hcases. left. apply (proj2 (hs_model_membership_congruent M classic HM
        z b a a E (hs_model_reflexive M HM a))). exact Hba.
Qed.

Theorem hss_ordinal_successor M (classic : h_classical) : hs_model M -> forall a b,
  hss_ordinal M a -> hss_successor M a b -> hss_ordinal M b.
Proof.
  intros HM a b [Htrans Hmembers] Hsucc. split.
  - intros z Hz t Ht. apply Hsucc. apply Hsucc in Hz as [E|Hza].
    + right. apply (proj1 (hs_model_membership_congruent M classic HM
        t t z a (hs_model_reflexive M HM t) E)). exact Ht.
    + right. now apply (Htrans z).
  - intros z Hz. apply Hsucc in Hz as [E|Hza].
    + eapply hss_transitive_proper; [exact classic|exact HM| |exact Htrans].
      now apply hs_model_symmetric.
    + now apply Hmembers.
Qed.

Theorem hss_nat_successor M (classic : h_classical) : hs_model M -> forall a b,
  hss_nat M a -> hss_successor M a b -> hss_nat M b.
Proof.
  intros HM a b [Hon Hcases] Hsucc. split.
  - eapply hss_ordinal_successor; eauto.
  - intros z [Hz|E].
    + apply Hsucc in Hz as [E|Hz]; apply Hcases; auto.
    + left. exists a. split; [exact Hon|]. intro t.
      rewrite (hs_model_membership_congruent M classic HM
        t t z b (hs_model_reflexive M HM t) E). apply Hsucc.
Qed.

Theorem hss_nat_proper M (classic : h_classical) : hs_model M -> forall a b,
  hs_equality M a b -> hss_nat M a -> hss_nat M b.
Proof.
  intros HM a b E H. apply (proj1 (hss_nat_template_denote M classic (fun _ => b))).
  apply (proj1 (hs_formula_denote_proper M classic HM (fun _ => a) (fun _ => b)
    h_nat_template (fun _ => E))).
  now apply (proj2 (hss_nat_template_denote M classic (fun _ => a))).
Qed.

Theorem hss_rank_margin_proper M (classic : h_classical) : hs_model M -> forall n a b,
  hs_equality M a b -> hss_rank_margin M n a -> hss_rank_margin M n b.
Proof.
  intros HM n a b E H.
  apply (proj1 (hss_rank_margin_template_denote M classic n (fun _ => b))).
  apply (proj1 (hs_formula_denote_proper M classic HM (fun _ => a) (fun _ => b)
    (h_rank_margin_template n) (fun _ => E))).
  now apply (proj2 (hss_rank_margin_template_denote M classic n (fun _ => a))).
Qed.

Print Assumptions hss_nat_member.
Print Assumptions hss_nat_successor.
Print Assumptions hss_rank_margin_proper.

Theorem hss_instance_denote M rho template args :
  hs_formula_denote M rho (h_instance template args) <->
  hs_formula_denote M (fun x => hs_term_denote M rho (h_slots args x)) template.
Proof. unfold h_instance. apply hs_formula_denote_subst. Qed.

Theorem hss_pow_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_pow_template <-> hss_pow M (rho 0) (rho 1).
Proof.
  unfold h_pow_template, hss_pow. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite hss_denote_mem.
  setoid_rewrite hss_subset_denote. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hss_pow_formula_denote M (classic : h_classical) rho a p :
  hs_formula_denote M rho (h_pow_formula a p) <->
  hss_pow M (hs_term_denote M rho a) (hs_term_denote M rho p).
Proof.
  unfold h_pow_formula. rewrite hss_instance_denote, (hss_pow_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

