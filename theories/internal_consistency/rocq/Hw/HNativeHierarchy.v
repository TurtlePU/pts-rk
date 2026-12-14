(** Native first-order H foundations.  Every use of Separation and induction
    below is indexed by an actual H formula.  The proof follows the definable
    well-founded class in Pakhomov, section 5; no external proof replay is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts.
Unset Implicit Arguments.

Definition hn_definable (M : h_setoid_structure) (P : hs_carrier M -> Prop) : Prop :=
  exists p rho, formula_wf TH p = true /\
    forall a, hs_formula_denote M (hs_extend M a rho) p <-> P a.

Theorem hn_formula_definable M p rho : formula_wf TH p = true ->
  hn_definable M (fun a => hs_formula_denote M (hs_extend M a rho) p).
Proof. intro H. exists p, rho. split; [exact H|intro a; reflexivity]. Qed.

Theorem hn_definable_not M P : hn_definable M P -> hn_definable M (fun a => ~ P a).
Proof.
  intros [p [rho [Hp He]]]. exists (Not p), rho. split; [exact Hp|].
  intro a. cbn. now rewrite He.
Qed.

Theorem hn_separation M (classic : h_classical) (HM : hs_model M) P :
  hn_definable M P -> forall a, exists b, forall x,
    hs_membership M x b <-> hs_membership M x a /\ P x.
Proof.
  intros [p [rho [Hp He]]] a.
  destruct (hs_model_separation M classic HM a rho p Hp) as [b Hb].
  exists b. intro x. now rewrite Hb, He.
Qed.

Definition hn_minimal M a b := hs_membership M a b /\
  forall x, hs_membership M x a -> ~ hs_membership M x b.
Definition hn_regular M a := forall b, hss_subset M b a ->
  (exists x, hs_membership M x b) -> exists x, hn_minimal M x b.
Definition hn_wellfounded M a :=
  (hss_transitive M (hs_hierarchy M a) /\ hss_subset M a (hs_hierarchy M a)) /\
  hn_regular M (hs_hierarchy M a).

Definition hn_regularity_template : formula :=
  All (Imp (subset (Var 0) (Var 1))
    (Imp (Ex (mem (Var 0) (Var 1)))
      (Ex (And (mem (Var 0) (Var 1))
        (All (Imp (mem (Var 0) (Var 1)) (Not (mem (Var 0) (Var 2))))))))).

Definition hn_wellfounded_template : formula :=
  And (And (instantiate1 h_transitive_template (vh (Var 0)))
           (subset (Var 0) (vh (Var 0))))
      (instantiate1 hn_regularity_template (vh (Var 0))).

Theorem hn_regularity_template_language : formula_wf TH hn_regularity_template = true.
Proof. reflexivity. Qed.
Theorem hn_wellfounded_template_language : formula_wf TH hn_wellfounded_template = true.
Proof. reflexivity. Qed.

Theorem hn_regularity_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hn_regularity_template <-> hn_regular M (rho 0).
Proof.
  unfold hn_regularity_template, hn_regular, hn_minimal.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite hss_subset_denote
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law
    |progress setoid_rewrite hss_denote_not].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hn_wellfounded_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hn_wellfounded_template <-> hn_wellfounded M (rho 0).
Proof.
  unfold hn_wellfounded_template, hn_wellfounded.
  repeat rewrite (hss_denote_and M classic).
  rewrite !hss_instantiate1_denote, hss_transitive_template_denote,
    (hn_regularity_denote M classic), hss_subset_denote.
  cbn [slots1 hs_term_denote vh]. reflexivity.
Qed.

Theorem hn_wellfounded_definable M (classic : h_classical) :
  hn_definable M (hn_wellfounded M).
Proof.
  exists hn_wellfounded_template, (fun _ => hs_default M).
  split; [reflexivity|]. intro a. apply hn_wellfounded_denote. exact classic.
Qed.

Theorem hn_intersection M (classic : h_classical) (HM : hs_model M) a b :
  exists c, forall x, hs_membership M x c <->
    hs_membership M x a /\ hs_membership M x b.
Proof.
  exact (hs_model_separation M classic HM a (fun _ => b) (mem (Var 0) (Var 1)) eq_refl).
Qed.

Lemma hn_regular_subset_witness M (classic : h_classical) (HM : hs_model M) a b c :
  hss_transitive M a -> hn_regular M a -> hss_subset M c a ->
  hs_membership M c b -> exists x, hn_minimal M x b.
Proof.
  intros Htrans Hreg Hsub Hcb. apply (classic _). intro Hnone.
  destruct (hn_intersection M classic HM a b) as [d Hd].
  assert (Hdn : ~ exists x, hs_membership M x d).
  { intros Hnonempty.
    destruct (Hreg d (fun x Hx => proj1 (proj1 (Hd x) Hx)) Hnonempty)
      as [x [Hxd Hmin]].
    apply Hnone. exists x. split; [exact (proj2 (proj1 (Hd x) Hxd))|].
    intros y Hy Hyb. apply (Hmin y Hy), (proj2 (Hd y)). split; [|exact Hyb].
    exact (Htrans x (proj1 (proj1 (Hd x) Hxd)) y Hy). }
  apply Hnone. exists c. split; [exact Hcb|]. intros x Hxc Hxb.
  apply Hdn. exists x. apply (proj2 (Hd x)). split; [now apply Hsub|exact Hxb].
Qed.

Theorem hn_wellfounded_progressive M (classic : h_classical) (HM : hs_model M) a :
  (forall b, hs_membership M b a -> hn_wellfounded M b) -> hn_wellfounded M a.
Proof.
  intro IH. split; [split|].
  - intros b Hb x Hx. apply (proj1 (hs_model_hierarchy M classic HM a b)) in Hb.
    destruct Hb as [c [Hca Hbc]].
    apply (proj2 (hs_model_hierarchy M classic HM a x)). exists c.
    split; [exact Hca|]. exact (proj1 (proj1 (IH c Hca)) x (Hbc x Hx)).
  - intros c Hca. apply (proj2 (hs_model_hierarchy M classic HM a c)).
    exists c. split; [exact Hca|exact (proj2 (proj1 (IH c Hca)))].
  - intros b Hsub [c Hcb].
    destruct (proj1 (hs_model_hierarchy M classic HM a c) (Hsub c Hcb))
      as [d [Hda Hcd]].
    destruct (IH d Hda) as [[Ht _] Hr].
    eapply hn_regular_subset_witness; eauto.
Qed.

Theorem hn_wellfounded_least M (classic : h_classical) (HM : hs_model M) P :
  hn_definable M P ->
  (forall a, (forall b, hs_membership M b a -> P b) -> P a) ->
  forall a, hn_wellfounded M a -> P a.
Proof.
  intros HP Hstep a [[Ht Ha] Hr].
  destruct (hn_separation M classic HM _ (hn_definable_not M P HP)
    (hs_hierarchy M a)) as [d Hd].
  assert (Hall : forall x, hs_membership M x (hs_hierarchy M a) -> P x).
  { intros x Hx. apply (classic _). intro Hnot.
    assert (Hxd : hs_membership M x d) by (apply (proj2 (Hd x)); auto).
    destruct (Hr d (fun z Hz => proj1 (proj1 (Hd z) Hz)) (ex_intro _ x Hxd))
      as [z [Hz Hmin]].
    apply (proj2 (proj1 (Hd z) Hz)), Hstep. intros u Hu.
    apply (classic _). intro Hnu. apply (Hmin u Hu), (proj2 (Hd u)).
    split; [exact (Ht z (proj1 (proj1 (Hd z) Hz)) u Hu)|exact Hnu]. }
  apply Hstep. intros x Hx. apply Hall, Ha, Hx.
Qed.

Definition hn_core M a := forall b, ~ hn_wellfounded M b ->
  hs_membership M a (hs_hierarchy M b).
Definition hn_core_template : formula :=
  All (Imp (Not hn_wellfounded_template) (mem (Var 1) (vh (Var 0)))).

Theorem hn_core_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hn_core_template <-> hn_core M (rho 0).
Proof.
  unfold hn_core_template, hn_core. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite hss_denote_not.
  setoid_rewrite (hn_wellfounded_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend vh mem]. reflexivity.
Qed.

Theorem hn_core_definable M (classic : h_classical) : hn_definable M (hn_core M).
Proof.
  exists hn_core_template, (fun _ => hs_default M). split; [reflexivity|].
  intro a. apply hn_core_denote. exact classic.
Qed.

Theorem hn_bad_child M (classic : h_classical) (HM : hs_model M) a :
  ~ hn_wellfounded M a -> exists b, hs_membership M b a /\ ~ hn_wellfounded M b.
Proof.
  intro Hbad. apply (classic _). intro Hnone. apply Hbad.
  apply hn_wellfounded_progressive; [exact classic|exact HM|].
  intros b Hb. apply (classic _). intro Hbadb. apply Hnone. exists b. auto.
Qed.

Theorem hn_core_progressive M (classic : h_classical) (HM : hs_model M) a :
  (forall b, hs_membership M b a -> hn_core M b) -> hn_core M a.
Proof.
  intros IH b Hb. destruct (hn_bad_child M classic HM b Hb) as [c [Hcb Hc]].
  apply (proj2 (hs_model_hierarchy M classic HM b a)). exists c.
  split; [exact Hcb|]. intros x Hx. exact (IH x Hx c Hc).
Qed.

Theorem hn_wellfounded_core M (classic : h_classical) (HM : hs_model M) a :
  hn_wellfounded M a -> hn_core M a.
Proof.
  apply (hn_wellfounded_least M classic HM (hn_core M));
    [apply hn_core_definable; exact classic|apply hn_core_progressive; assumption].
Qed.

Theorem hn_wellfounded_irreflexive M (classic : h_classical) (HM : hs_model M) a :
  hn_wellfounded M a -> ~ hs_membership M a a.
Proof.
  apply (hn_wellfounded_least M classic HM (fun x => ~ hs_membership M x x)).
  - exists (Not (mem (Var 0) (Var 0))), (fun _ => hs_default M).
    split; [reflexivity|intro x; reflexivity].
  - intros x IH Hx. exact (IH x Hx Hx).
Qed.

Theorem hn_wellfounded_all M (classic : h_classical) (HM : hs_model M) a :
  hn_wellfounded M a.
Proof.
  apply (classic _). intro Hbad.
  destruct (hn_separation M classic HM _ (hn_wellfounded_definable M classic)
    (hs_hierarchy M a)) as [b Hb].
  assert (Hwb : hn_wellfounded M b).
  { apply hn_wellfounded_progressive; [exact classic|exact HM|].
    intros x Hx. exact (proj2 (proj1 (Hb x) Hx)). }
  apply (hn_wellfounded_irreflexive M classic HM b Hwb).
  apply (proj2 (Hb b)). split; [|exact Hwb].
  exact (hn_wellfounded_core M classic HM b Hwb a Hbad).
Qed.

Theorem hn_definable_induction M (classic : h_classical) (HM : hs_model M) P :
  hn_definable M P ->
  (forall a, (forall b, hs_membership M b a -> P b) -> P a) -> forall a, P a.
Proof.
  intros HP Hstep a. apply (hn_wellfounded_least M classic HM P HP Hstep a).
  apply hn_wellfounded_all; assumption.
Qed.

Theorem hn_formula_induction M (classic : h_classical) (HM : hs_model M) p rho :
  formula_wf TH p = true ->
  (forall a, (forall b, hs_membership M b a ->
    hs_formula_denote M (hs_extend M b rho) p) ->
    hs_formula_denote M (hs_extend M a rho) p) ->
  forall a, hs_formula_denote M (hs_extend M a rho) p.
Proof.
  intro Hp. apply hn_definable_induction; [exact classic|exact HM|].
  now apply hn_formula_definable.
Qed.

Theorem hn_v_transitive M (classic : h_classical) (HM : hs_model M) a :
  hss_transitive M (hs_hierarchy M a).
Proof. exact (proj1 (proj1 (hn_wellfounded_all M classic HM a))). Qed.

Theorem hn_v_contains M (classic : h_classical) (HM : hs_model M) a :
  hss_subset M a (hs_hierarchy M a).
Proof. exact (proj2 (proj1 (hn_wellfounded_all M classic HM a))). Qed.

Theorem hn_v_regular M (classic : h_classical) (HM : hs_model M) a :
  hn_regular M (hs_hierarchy M a).
Proof. exact (proj2 (hn_wellfounded_all M classic HM a)). Qed.

Theorem hn_regularity M (classic : h_classical) (HM : hs_model M) a : hn_regular M a.
Proof.
  intros b Hba Hb. apply (hn_v_regular M classic HM a b); [|exact Hb].
  intros x Hx. apply (hn_v_contains M classic HM a), Hba, Hx.
Qed.

Theorem hn_no_self_membership M (classic : h_classical) (HM : hs_model M) a :
  ~ hs_membership M a a.
Proof.
  apply hn_wellfounded_irreflexive; [exact classic|exact HM|].
  apply hn_wellfounded_all; assumption.
Qed.

Theorem hn_v_member M (classic : h_classical) (HM : hs_model M) a b :
  hs_membership M a b -> hs_membership M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intro Hab. apply (proj2 (hs_model_hierarchy M classic HM b (hs_hierarchy M a))).
  exists a. split; [exact Hab|intros x Hx; exact Hx].
Qed.

Theorem hn_v_monotone M (classic : h_classical) (HM : hs_model M) a b :
  hss_subset M a b -> hss_subset M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intros Hab x Hx. apply (proj1 (hs_model_hierarchy M classic HM a x)) in Hx.
  destruct Hx as [z [Hz Hxz]]. apply (proj2 (hs_model_hierarchy M classic HM b x)).
  exists z. split; [now apply Hab|exact Hxz].
Qed.

Theorem hn_v_subset_closed M (classic : h_classical) (HM : hs_model M) a b c :
  hs_membership M a (hs_hierarchy M c) -> hss_subset M b a ->
  hs_membership M b (hs_hierarchy M c).
Proof.
  intros Ha Hsub. apply (proj1 (hs_model_hierarchy M classic HM c a)) in Ha.
  destruct Ha as [z [Hz Hza]]. apply (proj2 (hs_model_hierarchy M classic HM c b)).
  exists z. split; [exact Hz|]. intros x Hx. apply Hza, Hsub, Hx.
Qed.

Theorem hn_v_idempotent_subset M (classic : h_classical) (HM : hs_model M) a :
  hss_subset M (hs_hierarchy M (hs_hierarchy M a)) (hs_hierarchy M a).
Proof.
  apply (hn_definable_induction M classic HM
    (fun a => hss_subset M (hs_hierarchy M (hs_hierarchy M a)) (hs_hierarchy M a))).
  - exists (subset (vh (vh (Var 0))) (vh (Var 0))), (fun _ => hs_default M).
    split; [reflexivity|]. intro x. apply hss_subset_denote.
  - intros x IH y Hy.
    apply (proj1 (hs_model_hierarchy M classic HM (hs_hierarchy M x) y)) in Hy.
    destruct Hy as [c [Hc Hyc]].
    apply (proj1 (hs_model_hierarchy M classic HM x c)) in Hc.
    destruct Hc as [z [Hz Hcz]].
    apply (proj2 (hs_model_hierarchy M classic HM x y)). exists z.
    split; [exact Hz|]. intros t Ht. apply (IH z Hz).
    exact (hn_v_monotone M classic HM c (hs_hierarchy M z) Hcz t (Hyc t Ht)).
Qed.

Theorem hn_v_idempotent M (classic : h_classical) (HM : hs_model M) a :
  hs_equality M (hs_hierarchy M (hs_hierarchy M a)) (hs_hierarchy M a).
Proof.
  apply (proj2 (hs_model_extensionality M classic HM _ _)). intro x. split.
  - apply hn_v_idempotent_subset; assumption.
  - apply hn_v_contains; assumption.
Qed.

Theorem hn_v_hierarchy_closed M (classic : h_classical) (HM : hs_model M) a b :
  hs_membership M a (hs_hierarchy M b) ->
  hs_membership M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intro H. apply (hn_v_idempotent_subset M classic HM b).
  apply hn_v_member; assumption.
Qed.

Print Assumptions hn_wellfounded_all.
Print Assumptions hn_formula_induction.
Print Assumptions hn_regularity.
Print Assumptions hn_v_idempotent.
