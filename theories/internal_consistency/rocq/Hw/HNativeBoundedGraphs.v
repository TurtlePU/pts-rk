(** Native bounded relation graphs in an actual first-order H model.
    All comprehension instances below are displayed H formulas.  In particular,
    candidate graphs are quantified individually and never form a powerset of
    the graph ambient. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidCardinalSets HNativeRankWindows.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint hnb_slots (args : list term) (tail : nat) (n : nat) : term :=
  match args, n with
  | [], k => Var (tail + k)
  | a :: _, 0 => a
  | _ :: rest, S k => hnb_slots rest tail k
  end.
Definition hnb_embed (p : formula) (args : list term) (tail : nat) :=
  subst (hnb_slots args tail) p.

Definition hnb_eval2 M rho p a b :=
  hs_formula_denote M (hs_extend M a (hs_extend M b rho)) p.
Definition hnb_eval3 M rho p a b c :=
  hs_formula_denote M (hs_extend M a (hs_extend M b (hs_extend M c rho))) p.
Definition hnb_eval4 M rho p a b c d :=
  hs_formula_denote M
    (hs_extend M a (hs_extend M b (hs_extend M c (hs_extend M d rho)))) p.

Theorem hnb_slots_language args tail :
  Forall (fun t => term_wf TH t = true) args ->
  forall n, term_wf TH (hnb_slots args tail n) = true.
Proof.
  intro H. induction H; intros [|n]; cbn; auto.
Qed.

Theorem hnb_embed_language p args tail : formula_wf TH p = true ->
  Forall (fun t => term_wf TH t = true) args ->
  formula_wf TH (hnb_embed p args tail) = true.
Proof.
  intros Hp Ha. unfold hnb_embed. apply formula_wf_subst; [|exact Hp].
  now apply hnb_slots_language.
Qed.

Theorem hnb_embed_denote M rho p args tail :
  hs_formula_denote M rho (hnb_embed p args tail) <->
  hs_formula_denote M (fun n => hs_term_denote M rho (hnb_slots args tail n)) p.
Proof. unfold hnb_embed. apply hs_formula_denote_subst. Qed.

Theorem hnb_eval3_proper M (classic : h_classical) (HM : hs_model M)
    rho p a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hnb_eval3 M rho p a b c <-> hnb_eval3 M rho p a' b' c').
Proof.
  intros Ea Eb Ec. unfold hnb_eval3. apply (hs_formula_denote_proper M classic HM).
  intros [|[|[|n]]]; cbn [hs_extend]; auto using hs_model_reflexive.
Qed.

Theorem hnb_eval4_proper M (classic : h_classical) (HM : hs_model M)
    rho p a a' b b' c c' d d' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  hs_equality M d d' ->
  (hnb_eval4 M rho p a b c d <-> hnb_eval4 M rho p a' b' c' d').
Proof.
  intros Ea Eb Ec Ed. unfold hnb_eval4. apply (hs_formula_denote_proper M classic HM).
  intros [|[|[|[|n]]]]; cbn [hs_extend]; auto using hs_model_reflexive.
Qed.

Definition hnb_triple M a b c t :=
  exists u, hcs_opair M a b u /\ hcs_opair M u c t.
Definition hnb_rel M f a b c :=
  exists t, hs_membership M t f /\ hnb_triple M a b c t.
Definition hnb_no_junk M d f := forall t, hs_membership M t f ->
  exists a b c, hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hnb_triple M a b c t.
Definition hnb_repr M d f rho p := forall a b c,
  hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hnb_eval3 M rho p a b c.

Theorem hnb_triple_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_triple_template <->
  hnb_triple M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_triple_template, hnb_triple. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_opair_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnb_triple_formula_denote M (classic : h_classical) rho a b c t :
  hs_formula_denote M rho (h_triple_formula a b c t) <->
  hnb_triple M (hs_term_denote M rho a) (hs_term_denote M rho b)
    (hs_term_denote M rho c) (hs_term_denote M rho t).
Proof.
  unfold h_triple_formula. rewrite hss_instance_denote,
    (hnb_triple_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_triple_formula.

Theorem hnb_relation_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_relation_template <->
  hnb_rel M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_relation_template, hnb_rel. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hnb_triple_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hnb_relation_formula_denote M (classic : h_classical) rho f a b c :
  hs_formula_denote M rho (h_relation_formula f a b c) <->
  hnb_rel M (hs_term_denote M rho f) (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_relation_formula. rewrite hss_instance_denote,
    (hnb_relation_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_relation_formula.

Theorem hnb_no_junk_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_graph_no_junk_template <->
  hnb_no_junk M (rho 0) (rho 1).
Proof.
  unfold h_graph_no_junk_template, hnb_no_junk.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite (hnb_triple_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law].
  cbn [hs_formula_denote hs_term_denote hs_extend mem].
  split; intros H t Ht; specialize (H t Ht).
  - destruct H as [a [Ha [b [Hb [c [Hc H]]]]]]. exists a,b,c. auto.
  - destruct H as [a [b [c [Ha [Hb [Hc H]]]]]].
    exists a. split; [exact Ha|]. exists b. split; [exact Hb|].
    exists c. auto.
Qed.

Theorem hnb_embed2_denote M rho p a b tail :
  hs_formula_denote M rho (hnb_embed p [a;b] tail) <->
  hnb_eval2 M (fun n => rho (tail+n)) p
    (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  rewrite hnb_embed_denote. unfold hnb_eval2.
  apply hs_formula_denote_ext. intros [|[|n]]; reflexivity.
Qed.

Theorem hnb_embed3_denote M rho p a b c tail :
  hs_formula_denote M rho (hnb_embed p [a;b;c] tail) <->
  hnb_eval3 M (fun n => rho (tail+n)) p
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  rewrite hnb_embed_denote. unfold hnb_eval3.
  apply hs_formula_denote_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Theorem hnb_embed4_denote M rho p a b c d tail :
  hs_formula_denote M rho (hnb_embed p [a;b;c;d] tail) <->
  hnb_eval4 M (fun n => rho (tail+n)) p (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c) (hs_term_denote M rho d).
Proof.
  rewrite hnb_embed_denote. unfold hnb_eval4.
  apply hs_formula_denote_ext. intros [|[|[|[|n]]]]; reflexivity.
Qed.

Theorem hnb_opair_unique M (classic : h_classical) (HM : hs_model M) a b p q :
  hcs_opair M a b p -> hcs_opair M a b q -> hs_equality M p q.
Proof.
  intros [s [t [[Hs Ht] Hp]]] [u [v [[Hu Hv] Hq]]].
  pose proof (hcs_pair_unique M classic HM a a s u Hs Hu) as Esu.
  pose proof (hcs_pair_unique M classic HM a b t v Ht Hv) as Etv.
  apply (hcs_pair_unique M classic HM u v p q); [|exact Hq].
  eapply hcs_pair_transport; eauto using hs_model_reflexive.
Qed.

Theorem hnb_triple_unique M (classic : h_classical) (HM : hs_model M) a b c p q :
  hnb_triple M a b c p -> hnb_triple M a b c q -> hs_equality M p q.
Proof.
  intros [u [Hab Huc]] [v [Hab' Hvc]].
  pose proof (hnb_opair_unique M classic HM a b u v Hab Hab') as Euv.
  apply (hnb_opair_unique M classic HM v c p q); [|exact Hvc].
  eapply hcs_opair_transport; eauto using hs_model_reflexive.
Qed.

Theorem hnb_rel_at M (classic : h_classical) (HM : hs_model M) f a b c t :
  hnb_triple M a b c t -> (hnb_rel M f a b c <-> hs_membership M t f).
Proof.
  intro Hcode. split.
  - intros [u [Hu Hucode]].
    pose proof (hnb_triple_unique M classic HM a b c t u Hcode Hucode) as E.
    apply (proj2 (hs_model_membership_congruent M classic HM t u f f E
      (hs_model_reflexive M HM f))). exact Hu.
  - intro Ht. exists t. auto.
Qed.

Theorem hnb_graph_subset M (classic : h_classical) (HM : hs_model M) d f g :
  hnb_no_junk M d f -> (forall a b c, hnb_rel M f a b c -> hnb_rel M g a b c) ->
  hss_subset M f g.
Proof.
  intros Hnj Hrel t Ht. destruct (Hnj t Ht) as [a [b [c [_ [_ [_ Hcode]]]]]].
  apply (proj1 (hnb_rel_at M classic HM g a b c t Hcode)), Hrel.
  exists t. auto.
Qed.

Theorem hnb_graph_extensionality M (classic : h_classical) (HM : hs_model M) d f g :
  hnb_no_junk M d f -> hnb_no_junk M d g ->
  (forall a b c, hnb_rel M f a b c <-> hnb_rel M g a b c) -> hs_equality M f g.
Proof.
  intros Hf Hg Hrel. apply (proj2 (hs_model_extensionality M classic HM f g)).
  intro t. split.
  - apply (hnb_graph_subset M classic HM d f g Hf). intros a b c. apply Hrel.
  - apply (hnb_graph_subset M classic HM d g f Hg). intros a b c. apply Hrel.
Qed.

Definition hnb_member_template (p : formula) : formula :=
  Ex (Ex (Ex
    (And (mem (Var 2) (Var 4))
      (And (mem (Var 1) (Var 4))
        (And (mem (Var 0) (Var 4))
          (And (h_triple_formula (Var 2) (Var 1) (Var 0) (Var 3))
            (hnb_embed p [Var 2;Var 1;Var 0] 5))))))).

Theorem hnb_member_language p : formula_wf TH p = true ->
  formula_wf TH (hnb_member_template p) = true.
Proof.
  intro Hp. cbn [hnb_member_template formula_wf And Ex mem].
  rewrite h_triple_language by reflexivity.
  rewrite hnb_embed_language; [reflexivity|exact Hp|repeat constructor].
Qed.

Theorem hnb_member_denote M (classic : h_classical) rho p t d :
  hs_formula_denote M (hs_extend M t (hs_extend M d rho)) (hnb_member_template p) <->
  exists a b c, hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hnb_triple M a b c t /\ hnb_eval3 M rho p a b c.
Proof.
  unfold hnb_member_template.
  repeat first [progress setoid_rewrite (hnb_triple_formula_denote M classic)
    |progress setoid_rewrite hnb_embed3_denote
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnb_no_junk_formula_denote M (classic : h_classical) rho d f :
  hs_formula_denote M rho (h_graph_no_junk_formula d f) <->
  hnb_no_junk M (hs_term_denote M rho d) (hs_term_denote M rho f).
Proof.
  unfold h_graph_no_junk_formula. rewrite hss_instance_denote,
    (hnb_no_junk_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hnb_triple_proper M (classic : h_classical) (HM : hs_model M)
    a a' b b' c c' t t' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  hs_equality M t t' -> hnb_triple M a b c t -> hnb_triple M a' b' c' t'.
Proof.
  intros Ea Eb Ec Et [u [H1 H2]]. exists u. split.
  - eapply hcs_opair_transport; eauto using hs_model_reflexive.
  - eapply hcs_opair_transport; eauto using hs_model_reflexive.
Qed.

Theorem hnb_triple_injective M (classic : h_classical) (HM : hs_model M)
    a b c a' b' c' t :
  hnb_triple M a b c t -> hnb_triple M a' b' c' t ->
  hs_equality M a a' /\ hs_equality M b b' /\ hs_equality M c c'.
Proof.
  intros [u [Hab Huc]] [v [Hab' Hvc]].
  destruct (hcs_opair_injective M classic HM u c v c' t Huc Hvc) as [Euv Ec].
  assert (Habv : hcs_opair M a b v).
  { eapply hcs_opair_transport; eauto using hs_model_reflexive. }
  destruct (hcs_opair_injective M classic HM a b a' b' v Habv Hab') as [Ea Eb].
  tauto.
Qed.

Theorem hnb_rel_mono M f g a b c : hss_subset M f g ->
  hnb_rel M f a b c -> hnb_rel M g a b c.
Proof. intros H [t [Ht Hcode]]. exists t. split; auto. Qed.

Theorem hnb_rel_proper M (classic : h_classical) (HM : hs_model M)
    f a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  hnb_rel M f a b c -> hnb_rel M f a' b' c'.
Proof.
  intros Ea Eb Ec [t [Ht Hcode]]. exists t. split; [exact Ht|].
  eapply hnb_triple_proper; eauto using hs_model_reflexive.
Qed.

Theorem hnb_no_junk_range M (classic : h_classical) (HM : hs_model M) d f a b c :
  hnb_no_junk M d f -> hnb_rel M f a b c ->
  hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d.
Proof.
  intros Hnj [t [Ht Hcode]]. destruct (Hnj t Ht) as [x [y [z [Hx [Hy [Hz Hxyz]]]]]].
  destruct (hnb_triple_injective M classic HM a b c x y z t Hcode Hxyz) as [Ea [Eb Ec]].
  split; [|split].
  - apply (proj2 (hs_model_membership_congruent M classic HM a x d d Ea
      (hs_model_reflexive M HM d))). exact Hx.
  - apply (proj2 (hs_model_membership_congruent M classic HM b y d d Eb
      (hs_model_reflexive M HM d))). exact Hy.
  - apply (proj2 (hs_model_membership_congruent M classic HM c z d d Ec
      (hs_model_reflexive M HM d))). exact Hz.
Qed.

Theorem hnb_pair_exists_bounded M (classic : h_classical) (HM : hs_model M) a b d p :
  hs_membership M a d -> hs_membership M b d -> hss_pow M d p ->
  exists t, hs_membership M t p /\ hcs_pair M a b t.
Proof.
  intros Ha Hb Hp.
  destruct (hs_model_separation M classic HM d
    (fun n => match n with 0 => a | _ => b end)
    (Or (Eq (Var 0) (Var 1)) (Eq (Var 0) (Var 2))) eq_refl) as [t Ht].
  assert (Hpair : hcs_pair M a b t).
  { intro z. specialize (Ht z). rewrite (hss_denote_or M classic) in Ht.
    cbn [hs_formula_denote hs_term_denote hs_extend] in Ht.
    split; [tauto|]. intro H. apply Ht. split; [|exact H].
    destruct H as [E|E].
    - apply (proj2 (hs_model_membership_congruent M classic HM z a d d E
        (hs_model_reflexive M HM d))). exact Ha.
    - apply (proj2 (hs_model_membership_congruent M classic HM z b d d E
        (hs_model_reflexive M HM d))). exact Hb. }
  exists t. split; [|exact Hpair]. apply Hp.
  exact (hcs_pair_bound M classic HM a b t d Hpair Ha Hb).
Qed.

Theorem hnb_opair_exists_bounded M (classic : h_classical) (HM : hs_model M) a b d p q :
  hs_membership M a d -> hs_membership M b d -> hss_pow M d p -> hss_pow M p q ->
  exists t, hs_membership M t q /\ hcs_opair M a b t.
Proof.
  intros Ha Hb Hp Hq.
  destruct (hnb_pair_exists_bounded M classic HM a a d p Ha Ha Hp) as [s [Hs Hss]].
  destruct (hnb_pair_exists_bounded M classic HM a b d p Ha Hb Hp) as [u [Hu Hsu]].
  destruct (hnb_pair_exists_bounded M classic HM s u p q Hs Hu Hq) as [t [Ht Htcode]].
  exists t. split; [exact Ht|]. exists s,u. tauto.
Qed.

Theorem hnb_transitive_into_pow M d p : hss_transitive M d -> hss_pow M d p ->
  hss_subset M d p.
Proof. intros Hd Hp x Hx. apply Hp. now apply Hd. Qed.

Theorem hnb_triple_exists_bounded M (classic : h_classical) (HM : hs_model M)
    d p q r s a b c :
  hss_transitive M d -> hss_pow M d p -> hss_pow M p q -> hss_pow M q r ->
  hss_pow M r s -> hs_membership M a d -> hs_membership M b d -> hs_membership M c d ->
  exists t, hs_membership M t s /\ hnb_triple M a b c t.
Proof.
  intros Hd Hp Hq Hr Hs Ha Hb Hc.
  destruct (hnb_opair_exists_bounded M classic HM a b d p q Ha Hb Hp Hq) as [u [Hu Hucode]].
  assert (Hcq : hs_membership M c q).
  { apply Hq. intros x Hx. apply (hnb_transitive_into_pow M d p Hd Hp).
    exact (Hd c Hc x Hx). }
  destruct (hnb_opair_exists_bounded M classic HM u c q r s Hu Hcq Hr Hs) as [t [Ht Htcode]].
  exists t. split; [exact Ht|]. exists u. tauto.
Qed.

Theorem hnb_triple_bound M (classic : h_classical) (HM : hs_model M)
    d p q r s a b c t :
  hss_transitive M d -> hss_pow M d p -> hss_pow M p q -> hss_pow M q r ->
  hss_pow M r s -> hs_membership M a d -> hs_membership M b d -> hs_membership M c d ->
  hnb_triple M a b c t -> hs_membership M t s.
Proof.
  intros Hd Hp Hq Hr Hs Ha Hb Hc [u [Habu Huct]].
  assert (Huq : hs_membership M u q).
  { exact (hcs_opair_bound M classic HM a b u d p q Ha Hb Hp Hq Habu). }
  assert (Hcq : hs_membership M c q).
  { apply Hq. intros x Hx. apply (hnb_transitive_into_pow M d p Hd Hp).
    exact (Hd c Hc x Hx). }
  exact (hcs_opair_bound M classic HM u c t q r s Huq Hcq Hr Hs Huct).
Qed.


Theorem hnb_graph_comprehension M (classic : h_classical) (HM : hs_model M)
    d p q r s rho theta :
  hss_transitive M d -> hss_pow M d p -> hss_pow M p q -> hss_pow M q r ->
  hss_pow M r s -> formula_wf TH theta = true ->
  exists f, hnb_no_junk M d f /\ hss_subset M f s /\ hnb_repr M d f rho theta.
Proof.
  intros Hd Hp Hq Hr Hs Htheta.
  destruct (hs_model_separation M classic HM s (hs_extend M d rho)
    (hnb_member_template theta) (hnb_member_language theta Htheta)) as [f Hf].
  assert (Hrepr : forall t, hs_membership M t f <->
    exists a b c, hs_membership M a d /\ hs_membership M b d /\
      hs_membership M c d /\ hnb_triple M a b c t /\ hnb_eval3 M rho theta a b c).
  { intro t. rewrite Hf, (hnb_member_denote M classic). split; [tauto|].
    intros [a [b [c [Ha [Hb [Hc [Hcode Htheta']]]]]]]. split.
    - exact (hnb_triple_bound M classic HM d p q r s a b c t
        Hd Hp Hq Hr Hs Ha Hb Hc Hcode).
    - exists a,b,c. auto. }
  exists f. split.
  - intros t Ht. destruct (proj1 (Hrepr t) Ht)
      as [a [b [c [Ha [Hb [Hc [Hcode _]]]]]]]. exists a,b,c. auto.
  - split.
    + intros t Ht. exact (proj1 (proj1 (Hf t) Ht)).
    + intros a b c. split.
      * intros [t [Ht Hcode]]. destruct (proj1 (Hrepr t) Ht)
          as [x [y [z [Hx [Hy [Hz [Hxyz Hvalue]]]]]]].
        destruct (hnb_triple_injective M classic HM a b c x y z t Hcode Hxyz)
          as [Ea [Eb Ec]]. repeat split.
        -- apply (proj2 (hs_model_membership_congruent M classic HM a x d d Ea
             (hs_model_reflexive M HM d))). exact Hx.
        -- apply (proj2 (hs_model_membership_congruent M classic HM b y d d Eb
             (hs_model_reflexive M HM d))). exact Hy.
        -- apply (proj2 (hs_model_membership_congruent M classic HM c z d d Ec
             (hs_model_reflexive M HM d))). exact Hz.
        -- apply (proj2 (hnb_eval3_proper M classic HM rho theta a x b y c z Ea Eb Ec)).
           exact Hvalue.
      * intros [Ha [Hb [Hc Hvalue]]].
        destruct (hnb_triple_exists_bounded M classic HM d p q r s a b c
          Hd Hp Hq Hr Hs Ha Hb Hc) as [t [Ht Hcode]].
        exists t. split; [|exact Hcode]. apply (proj2 (Hrepr t)). exists a,b,c. auto.
Qed.

Theorem hnb_graph_comprehension_margin M (classic : h_classical) (HM : hs_model M)
    d rho theta : hss_transitive M d -> hss_rank_margin M 4 d ->
  formula_wf TH theta = true -> exists f, hnb_no_junk M d f /\ hnb_repr M d f rho theta.
Proof.
  intros Hd Hmargin Htheta.
  destruct (hn_four_powersets M classic HM d Hmargin)
    as [p [q [r [s [Hp [Hq [Hr Hs]]]]]]].
  destruct (hnb_graph_comprehension M classic HM d p q r s rho theta
    Hd Hp Hq Hr Hs Htheta) as [f [Hnj [_ Hrepr]]]. exists f. auto.
Qed.

Print Assumptions hnb_triple_bound.
Print Assumptions hnb_graph_extensionality.
Print Assumptions hnb_graph_comprehension.
Print Assumptions hnb_graph_comprehension_margin.

