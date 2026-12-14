(** Ordinal comparison, natural induction and finite rank room, proved from
    the native first-order hierarchy foundation.  Successors are constructed
    only when a membership bound supplies space. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy.
Unset Implicit Arguments.

Theorem hn_ordinal_member M a b : hss_ordinal M a -> hs_membership M b a ->
  hss_ordinal M b.
Proof.
  intros [Ht Hmembers] Hb. split; [now apply Hmembers|].
  intros x Hx. apply Hmembers. exact (Ht b Hb x Hx).
Qed.

Definition hn_ordinal_comparison M a := hss_ordinal M a -> forall b,
  hss_ordinal M b -> hs_membership M a b \/
    hs_equality M a b \/ hs_membership M b a.
Definition hn_ordinal_comparison_template : formula :=
  Imp h_ordinal_template
    (All (Imp h_ordinal_template
      (Or (mem (Var 1) (Var 0))
        (Or (Eq (Var 1) (Var 0)) (mem (Var 0) (Var 1)))))).

Theorem hn_ordinal_comparison_definable M (classic : h_classical) :
  hn_definable M (hn_ordinal_comparison M).
Proof.
  exists hn_ordinal_comparison_template, (fun _ => hs_default M).
  split; [reflexivity|]. intro a.
  unfold hn_ordinal_comparison_template, hn_ordinal_comparison.
  rewrite hss_denote_imp, (hss_ordinal_template_denote M classic), hss_denote_all.
  setoid_rewrite hss_denote_imp.
  setoid_rewrite (hss_ordinal_template_denote M classic).
  repeat setoid_rewrite (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Lemma hn_comparison_subset M (classic : h_classical) (HM : hs_model M) a b :
  (forall x, hs_membership M x a -> hn_ordinal_comparison M x) ->
  hss_ordinal M a -> hss_ordinal M b -> ~ hs_membership M b a -> hss_subset M a b.
Proof.
  intros IH Ha Hb Hnot x Hxa.
  destruct (IH x Hxa (hn_ordinal_member M a x Ha Hxa) b Hb) as [H|[E|H]];
    [exact H|exfalso|exfalso]; apply Hnot.
  - apply (proj1 (hs_model_membership_congruent M classic HM x b a a E
      (hs_model_reflexive M HM a))). exact Hxa.
  - exact (proj1 Ha x Hxa b H).
Qed.

Theorem hn_ordinal_comparison_progressive M (classic : h_classical) (HM : hs_model M) a :
  (forall x, hs_membership M x a -> hn_ordinal_comparison M x) ->
  hn_ordinal_comparison M a.
Proof.
  intros IH Ha b Hb.
  assert (Hba : hs_membership M b a \/ ~ hs_membership M b a) by (apply classic; tauto).
  destruct Hba as [Hba|Hba]; [now right; right|].
  assert (E : hs_equality M a b \/ ~ hs_equality M a b) by (apply classic; tauto).
  destruct E as [E|Hne]; [now right; left|]. left.
  pose proof (hn_comparison_subset M classic HM a b IH Ha Hb Hba) as Hab.
  destruct (hs_model_separation M classic HM b (fun _ => a)
    (Not (mem (Var 0) (Var 1))) eq_refl) as [d Hd].
  assert (Hspec : forall x, hs_membership M x d <->
    hs_membership M x b /\ ~ hs_membership M x a) by exact Hd.
  assert (Hnonempty : exists x, hs_membership M x d).
  { apply classic. intro Hnone. apply Hne.
    apply (proj2 (hs_model_extensionality M classic HM a b)). intro x. split.
    - apply Hab.
    - intro Hxb. apply classic. intro Hxa. apply Hnone.
      exists x. apply Hspec. auto. }
  destruct (hn_regularity M classic HM b d
    (fun x Hx => proj1 (proj1 (Hspec x) Hx)) Hnonempty) as [c [Hcd Hmin]].
  destruct (proj1 (Hspec c) Hcd) as [Hcb Hca].
  assert (Hac : hss_subset M a c).
  { apply (hn_comparison_subset M classic HM a c IH Ha
      (hn_ordinal_member M b c Hb Hcb) Hca). }
  assert (Hsub : hss_subset M c a).
  { intros x Hxc. apply classic. intro Hxa. apply (Hmin x Hxc), Hspec.
    split; [exact (proj1 Hb c Hcb x Hxc)|exact Hxa]. }
  assert (Eac : hs_equality M a c).
  { apply (proj2 (hs_model_extensionality M classic HM a c)). intro x.
    split; [apply Hac|apply Hsub]. }
  apply (proj2 (hs_model_membership_congruent M classic HM a c b b Eac
    (hs_model_reflexive M HM b))). exact Hcb.
Qed.

Theorem hn_ordinal_trichotomy M (classic : h_classical) (HM : hs_model M) a b :
  hss_ordinal M a -> hss_ordinal M b ->
  hs_membership M a b \/ hs_equality M a b \/ hs_membership M b a.
Proof.
  intros Ha Hb. exact (hn_definable_induction M classic HM (hn_ordinal_comparison M)
    (hn_ordinal_comparison_definable M classic)
    (hn_ordinal_comparison_progressive M classic HM) a Ha b Hb).
Qed.

Theorem hn_nat_definable_induction M (classic : h_classical) (HM : hs_model M) P :
  hn_definable M P ->
  (forall e, hss_nat M e -> hss_empty M e -> P e) ->
  (forall a b, hss_nat M a -> hss_nat M b -> hss_successor M a b -> P a -> P b) ->
  forall x, hss_nat M x -> P x.
Proof.
  intros [p [rho [Hp Hdenote]]] Hbase Hstep.
  apply (hn_definable_induction M classic HM (fun x => hss_nat M x -> P x)).
  - exists (Imp h_nat_template p), rho. split.
    + change (formula_wf TH h_nat_template && formula_wf TH p = true).
      now rewrite h_nat_template_language, Hp.
    + intro x. rewrite hss_denote_imp, (hss_nat_template_denote M classic), Hdenote.
      reflexivity.
  - intros x IH Hx.
    destruct (proj2 Hx x (or_intror (hs_model_reflexive M HM x)))
      as [[a [_ Hax]]|Hempty]; [|now apply Hbase].
    pose proof (hss_successor_member M HM a x Hax) as Hmem.
    pose proof (hss_nat_member M classic HM x a Hx Hmem) as Ha.
    apply (Hstep a x Ha Hx Hax), (IH a Hmem Ha).
Qed.

Theorem hn_nat_formula_induction M (classic : h_classical) (HM : hs_model M) p rho :
  formula_wf TH p = true ->
  (forall e, hss_nat M e -> hss_empty M e -> hs_formula_denote M (hs_extend M e rho) p) ->
  (forall a b, hss_nat M a -> hss_nat M b -> hss_successor M a b ->
    hs_formula_denote M (hs_extend M a rho) p ->
    hs_formula_denote M (hs_extend M b rho) p) ->
  forall x, hss_nat M x -> hs_formula_denote M (hs_extend M x rho) p.
Proof.
  intro Hp. apply hn_nat_definable_induction; [exact classic|exact HM|].
  now apply hn_formula_definable.
Qed.

Theorem hn_member_subset_in_v M (classic : h_classical) (HM : hs_model M) a b c :
  hs_membership M a b -> hss_subset M c a -> hs_membership M c (hs_hierarchy M b).
Proof.
  intros Hab Hca. apply (proj2 (hs_model_hierarchy M classic HM b c)).
  exists a. split; [exact Hab|]. intros x Hx. apply (hn_v_contains M classic HM a), Hca, Hx.
Qed.

Theorem hn_successor_rank_bound M (classic : h_classical) (HM : hs_model M) a b c :
  hs_membership M a c -> hss_successor M a b -> hss_subset M b (hs_hierarchy M c).
Proof.
  intros Hac Hsucc x Hx. apply Hsucc in Hx as [E|Hx].
  - apply (proj2 (hs_model_membership_congruent M classic HM x a
      (hs_hierarchy M c) (hs_hierarchy M c) E (hs_model_reflexive M HM _))).
    exact (hn_v_contains M classic HM c a Hac).
  - exact (hn_v_transitive M classic HM c a (hn_v_contains M classic HM c a Hac) x Hx).
Qed.

Theorem hn_successor_exists M (classic : h_classical) (HM : hs_model M) a b :
  hs_membership M a b -> exists c, hss_successor M a c.
Proof.
  intro Hab.
  destruct (hs_model_separation M classic HM (hs_hierarchy M b) (fun _ => a)
    (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1))) eq_refl) as [c Hc].
  exists c. intro x. rewrite Hc, (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. split; [tauto|].
  intro Hx. split; [|exact Hx].
  pose proof (hn_v_contains M classic HM b a Hab) as HaV.
  destruct Hx as [E|Hx].
  - apply (proj2 (hs_model_membership_congruent M classic HM x a
      (hs_hierarchy M b) (hs_hierarchy M b) E (hs_model_reflexive M HM _))). exact HaV.
  - exact (hn_v_transitive M classic HM b a HaV x Hx).
Qed.

Theorem hn_rank_margin_vclosed M (classic : h_classical) (HM : hs_model M) n a :
  hss_rank_margin M n a -> hss_rank_margin M n (hs_hierarchy M a).
Proof.
  revert a. induction n as [|n IH]; intros a H; cbn in *.
  - apply hs_model_reflexive. exact HM.
  - destruct H as [b [Hab Hb]]. exists (hs_hierarchy M b). split.
    + now apply hn_v_member.
    + now apply IH.
Qed.

Theorem hn_rank_margin_member M (classic : h_classical) (HM : hs_model M) n a b :
  hs_membership M a b -> hss_rank_margin M n b -> hss_rank_margin M n a.
Proof.
  destruct n as [|n]; intros Hab Hb; cbn in *.
  - apply hs_model_reflexive. exact HM.
  - destruct Hb as [c [Hbc Hc]]. exists (hs_hierarchy M c). split.
    + exact (hn_v_transitive M classic HM c b (hn_v_contains M classic HM c b Hbc) a Hab).
    + now apply hn_rank_margin_vclosed.
Qed.

Theorem hn_rank_margin_subset M (classic : h_classical) (HM : hs_model M) n a b :
  hss_subset M a b -> hss_rank_margin M n b -> hss_rank_margin M n a.
Proof.
  destruct n as [|n]; intros Hab Hb; cbn in *.
  - apply hs_model_reflexive. exact HM.
  - destruct Hb as [c [Hbc Hc]]. exists (hs_hierarchy M c). split.
    + eapply hn_member_subset_in_v; eauto.
    + now apply hn_rank_margin_vclosed.
Qed.

Theorem hn_rank_margin_successor M (classic : h_classical) (HM : hs_model M) n a b :
  hss_successor M a b -> hss_rank_margin M (S n) a -> hss_rank_margin M n b.
Proof.
  intros Hsucc [c [Hac Hc]].
  apply (hn_rank_margin_subset M classic HM n b (hs_hierarchy M c)).
  - eapply hn_successor_rank_bound; eauto.
  - now apply hn_rank_margin_vclosed.
Qed.

Theorem hn_rank_margin_successor_exists M (classic : h_classical) (HM : hs_model M) n a :
  hss_rank_margin M (S n) a ->
  exists b, hss_successor M a b /\ hss_rank_margin M n b.
Proof.
  intros Hmargin. destruct Hmargin as [c [Hac Hc]].
  destruct (hn_successor_exists M classic HM a c Hac) as [b Hb].
  exists b. split; [exact Hb|].
  apply (hn_rank_margin_successor M classic HM n a b Hb). exists c. auto.
Qed.

Theorem hn_nat_rank_room M (classic : h_classical) (HM : hs_model M) n a :
  hss_nat M a -> hss_rank_margin M (S n) a ->
  exists b, hss_nat M b /\ hss_rank_margin M n b /\ hs_membership M a b.
Proof.
  intros Ha Hmargin.
  destruct (hn_rank_margin_successor_exists M classic HM n a Hmargin) as [b [Hb Hroom]].
  exists b. split; [eapply hss_nat_successor; eauto|].
  split; [exact Hroom|eapply hss_successor_member; eauto].
Qed.

Print Assumptions hn_ordinal_trichotomy.
Print Assumptions hn_nat_formula_induction.
Print Assumptions hn_rank_margin_successor_exists.
Print Assumptions hn_nat_rank_room.
