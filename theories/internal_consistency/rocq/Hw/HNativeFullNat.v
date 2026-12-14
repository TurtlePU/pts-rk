(** Native laws of the literal full-NAT arithmetic formulas.  The five
    finite extension stages are the existing syntax, interpreted directly. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HFullNatGraphs HNativeFullNatSyntax HNativeTopExtension HNativeHierarchy HNativeOrdinals
  HNativeBoundedGraphs HNativeAddition HNativeAdditionSyntax HNativeAdditionLaws HNativeAdditionSeed.
Import ListNotations.
Unset Implicit Arguments.

Definition hnf_add_stage M n a b c :=
  hs_template_denote M [a;b;c] (hns_add_stage_template n).
Definition hnf_mul_stage M n a b c :=
  hs_template_denote M [a;b;c] (hns_mul_stage_template n).
Definition hnf_exp_stage M n b c :=
  hs_template_denote M [b;c] (hns_exp_stage_template n).

Theorem hnf_add_stage_lift M (classic : h_classical) (HM : hs_model M) n a b c :
  hnf_add_stage M (S n) a b c <-> hns_add_lift M (hnf_add_stage M n) a b c.
Proof.
  unfold hnf_add_stage at 1. unfold hs_template_denote.
  change (hs_formula_denote M (hs_slots M [a;b;c])
    (hns_add_lift_template (hns_add_stage_template n)) <->
      hns_add_lift M (hnf_add_stage M n) a b c).
  exact (hns_add_lift_denote M classic HM _ _ (hns_add_stage_scoped n)).
Qed.
Theorem hnf_mul_stage_lift M (classic : h_classical) (HM : hs_model M) n a b c :
  hnf_mul_stage M (S n) a b c <-> hns_mul_lift M (hnf_mul_stage M n) a b c.
Proof.
  unfold hnf_mul_stage at 1. unfold hs_template_denote.
  change (hs_formula_denote M (hs_slots M [a;b;c])
    (hns_mul_lift_template (hns_mul_stage_template n)) <->
      hns_mul_lift M (hnf_mul_stage M n) a b c).
  exact (hns_mul_lift_denote M classic HM _ _ (hns_mul_stage_scoped n)).
Qed.
Theorem hnf_exp_stage_lift M (classic : h_classical) (HM : hs_model M) n b c :
  hnf_exp_stage M (S n) b c <-> hns_exp_lift M (hnf_exp_stage M n) b c.
Proof.
  unfold hnf_exp_stage at 1. unfold hs_template_denote.
  change (hs_formula_denote M (hs_slots M [b;c])
    (hns_exp_lift_template (hns_exp_stage_template n)) <->
      hns_exp_lift M (hnf_exp_stage M n) b c).
  exact (hns_exp_lift_denote M classic HM _ _ (hns_exp_stage_scoped n)).
Qed.

Theorem hnf_add_stage5 M a b c : hfg_add M a b c <-> hnf_add_stage M 5 a b c.
Proof. unfold hfg_add, hnf_add_stage. rewrite hns_add_exact_syntax. reflexivity. Qed.
Theorem hnf_mul_stage5 M a b c : hfg_mul M a b c <-> hnf_mul_stage M 5 a b c.
Proof. unfold hfg_mul, hnf_mul_stage. rewrite hns_mul_exact_syntax. reflexivity. Qed.
Theorem hnf_exp_stage5 M b c : hfg_exp M b c <-> hnf_exp_stage M 5 b c.
Proof. unfold hfg_exp, hnf_exp_stage. rewrite hns_exp_exact_syntax. reflexivity. Qed.

Theorem hnf_empty_nat M (classic : h_classical) (HM : hs_model M) z :
  hss_empty M z -> hss_nat M z.
Proof.
  intro Hz. split.
  - split; intros x Hx; exfalso; exact (Hz x Hx).
  - intros x [Hx|E]; [exfalso; exact (Hz x Hx)|].
    right. intros t Ht. apply (Hz t).
    exact (proj1 (hs_model_membership_congruent M classic HM t t x z
      (hs_model_reflexive M HM t) E) Ht).
Qed.

Theorem hnf_one_natural M (classic : h_classical) (HM : hs_model M) c :
  hfg_one M c -> hss_nat M c.
Proof.
  rewrite (hfg_one_adequate M classic). intros [z [Hz Hzc]].
  exact (hss_nat_successor M classic HM z c (hnf_empty_nat M classic HM z Hz) Hzc).
Qed.
Theorem hnf_one_nonempty M (classic : h_classical) (HM : hs_model M) c :
  hfg_one M c -> ~ hss_empty M c.
Proof.
  rewrite (hfg_one_adequate M classic). intros [z [_ Hzc]] Hc.
  exact (Hc z (hss_successor_member M HM z c Hzc)).
Qed.

Theorem hnf_add_zero M (classic : h_classical) (HM : hs_model M) a z c :
  hss_nat M a -> hss_empty M z -> (hfg_add M a z c <-> hs_equality M c a).
Proof.
  intros Ha Hz. rewrite hnf_add_stage5, (hnf_add_stage_lift M classic HM 4).
  unfold hns_add_lift. split.
  - intros [_ [_ [_ [[_ E]|[n [q [Hnz _]]]]]]]; [exact E|].
    exfalso. exact (Hz n (hss_successor_member M HM n z Hnz)).
  - intro E. split; [exact Ha|]. split; [exact (hnf_empty_nat M classic HM z Hz)|].
    split.
    + exact (hss_nat_proper M classic HM a c (hs_model_symmetric M HM c a E) Ha).
    + left. auto.
Qed.

Theorem hnf_mul_zero M (classic : h_classical) (HM : hs_model M) a z c :
  hss_nat M a -> hss_empty M z -> (hfg_mul M a z c <-> hss_empty M c).
Proof.
  intros Ha Hz. rewrite hnf_mul_stage5, (hnf_mul_stage_lift M classic HM 4).
  unfold hns_mul_lift. split.
  - intros [_ [_ [_ [[Hc _]|[_ [n [q [Hnz _]]]]]]]]; [exact Hc|].
    exfalso. exact (Hz n (hss_successor_member M HM n z Hnz)).
  - intro Hc. split; [exact Ha|]. split; [exact (hnf_empty_nat M classic HM z Hz)|].
    split; [exact (hnf_empty_nat M classic HM c Hc)|]. left. auto.
Qed.

Theorem hnf_mul_left_zero M (classic : h_classical) (HM : hs_model M) a b c :
  hss_empty M a -> hss_nat M b -> (hfg_mul M a b c <-> hss_empty M c).
Proof.
  intros Ha Hb. rewrite hnf_mul_stage5, (hnf_mul_stage_lift M classic HM 4).
  unfold hns_mul_lift. split.
  - intros [_ [_ [_ [[Hc _]|[Hnon _]]]]]; [exact Hc|contradiction].
  - intro Hc. split; [exact (hnf_empty_nat M classic HM a Ha)|]. split; [exact Hb|].
    split; [exact (hnf_empty_nat M classic HM c Hc)|]. left. auto.
Qed.

Theorem hnf_exp_zero M (classic : h_classical) (HM : hs_model M) z c :
  hss_empty M z -> (hfg_exp M z c <-> hfg_one M c).
Proof.
  intro Hz. rewrite hnf_exp_stage5, (hnf_exp_stage_lift M classic HM 4).
  unfold hns_exp_lift. split.
  - intros [_ [_ [[_ Hc]|[n [q [Hnz _]]]]]]; [exact Hc|].
    exfalso. exact (Hz n (hss_successor_member M HM n z Hnz)).
  - intro Hc. split; [exact (hnf_empty_nat M classic HM z Hz)|].
    split; [exact (hnf_one_natural M classic HM c Hc)|]. left. auto.
Qed.

Print Assumptions hnf_add_zero.
Print Assumptions hnf_mul_zero.
Print Assumptions hnf_exp_zero.

Theorem hnf_empty_proper M (classic : h_classical) (HM : hs_model M) a b :
  hs_equality M a b -> hss_empty M a -> hss_empty M b.
Proof.
  intros E Ha x Hx. apply (Ha x).
  exact (proj2 (hs_model_membership_congruent M classic HM x x a b
    (hs_model_reflexive M HM x) E) Hx).
Qed.

Theorem hnf_add_proper M (classic : h_classical) (HM : hs_model M) a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hfg_add M a b c <-> hfg_add M a' b' c').
Proof. unfold hfg_add. exact (hns_template3_proper M classic HM _ a a' b b' c c'). Qed.
Theorem hnf_mul_proper M (classic : h_classical) (HM : hs_model M) a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hfg_mul M a b c <-> hfg_mul M a' b' c').
Proof. unfold hfg_mul. exact (hns_template3_proper M classic HM _ a a' b b' c c'). Qed.
Theorem hnf_exp_proper M (classic : h_classical) (HM : hs_model M) b b' c c' :
  hs_equality M b b' -> hs_equality M c c' ->
  (hfg_exp M b c <-> hfg_exp M b' c').
Proof. unfold hfg_exp. exact (hns_template2_proper M classic HM _ b b' c c'). Qed.

(** The common stabilization theorem also applies to a presentation of the
    stages by semantic equivalences.  This keeps the arithmetic instances
    independent of the encoding of conjunction in first-order syntax. *)
Theorem hnf_finite_stable X base step (R : nat -> X -> Prop)
    (invariant : X -> Prop) (depth : nat -> X -> Prop) room :
  (forall n x, R (S n) x <-> hnt_lift X base step (R n) x) ->
  (forall x, depth 0 x) ->
  (forall x, R 0 x -> R 1 x) ->
  (forall n x, R n x -> invariant x) ->
  (forall n x y, step x y -> invariant y -> depth n x -> depth (S n) y) ->
  (forall x, R 1 x -> depth room x -> R 0 x) ->
  forall x, R room x <-> hnt_lift X base step (R room) x.
Proof.
  intros Hrec Hzero Hup Hinv Hdepth Hcompress.
  assert (Heq : forall n x, R n x <-> hnt_iterate X base step (R 0) n x).
  { intro n. induction n as [|n IH]; intro x; [reflexivity|].
    rewrite Hrec. cbn [hnt_iterate]. unfold hnt_lift. split.
    - intros [Hb|[y [Hs Hy]]]; [now left|]. right. exists y. split; [exact Hs|now apply IH].
    - intros [Hb|[y [Hs Hy]]]; [now left|]. right. exists y. split; [exact Hs|now apply IH]. }
  assert (Hstable : forall x, hnt_iterate X base step (R 0) room x <->
    hnt_lift X base step (hnt_iterate X base step (R 0) room) x).
  { apply (hnt_iterate_stable X base step (R 0) invariant depth room).
    - exact Hzero.
    - intros x Hx. apply (proj1 (Hrec 0 x)), Hup, Hx.
    - intros n x Hx. apply (Hinv n x), (proj2 (Heq n x)), Hx.
    - exact Hdepth.
    - intros x Hx Hd. apply (Hcompress x); [apply (proj2 (Hrec 0 x)), Hx|exact Hd]. }
  intro x. rewrite (Heq room x), (Hstable x). unfold hnt_lift. split.
  - intros [Hb|[y [Hs Hy]]]; [now left|]. right. exists y. split; [exact Hs|now apply Heq].
  - intros [Hb|[y [Hs Hy]]]; [now left|]. right. exists y. split; [exact Hs|now apply Heq].
Qed.

Theorem hnf_predecessor_unique M (classic : h_classical) (HM : hs_model M) n m b :
  hss_nat M n -> hss_successor M n b -> hss_successor M m b -> hs_equality M n m.
Proof.
  intros Hn Hnb Hmb.
  destruct (proj1 (Hmb n) (hss_successor_member M HM n b Hnb)) as [E|Hnm]; [exact E|].
  destruct (proj1 (Hnb m) (hss_successor_member M HM m b Hmb)) as [E|Hmn].
  - now apply hs_model_symmetric.
  - exfalso. apply (hn_no_self_membership M classic HM n).
    exact (proj1 (proj1 Hn) m Hmn n Hnm).
Qed.

Theorem hnf_add_successor_from_stable M (classic : h_classical) (HM : hs_model M) :
  (forall a b c, hfg_add M a b c <-> hns_add_lift M (hfg_add M) a b c) ->
  forall a n b c, hss_successor M n b ->
  (hfg_add M a b c <-> exists r, hfg_add M a n r /\ hss_successor M r c).
Proof.
  intros Hstable a n b c Hnb. split.
  - intro H. pose proof (hns_full_add_naturals M classic HM a b c H) as [_ [Hb _]].
    pose proof (hss_nat_member M classic HM b n Hb (hss_successor_member M HM n b Hnb)) as Hn.
    apply Hstable in H. destruct H as [_ [_ [_ [[Hb0 _]|[m [r [Hmb [Hrc Har]]]]]]]].
    + exfalso. exact (Hb0 n (hss_successor_member M HM n b Hnb)).
    + exists r. split; [|exact Hrc].
      apply (proj2 (hnf_add_proper M classic HM a a n m r r
        (hs_model_reflexive M HM a) (hnf_predecessor_unique M classic HM n m b Hn Hnb Hmb)
        (hs_model_reflexive M HM r))). exact Har.
  - intros [r [Har Hrc]].
    destruct (hns_full_add_naturals M classic HM a n r Har) as [Ha [Hn Hr]].
    apply Hstable. unfold hns_add_lift.
    split; [exact Ha|]. split; [exact (hss_nat_successor M classic HM n b Hn Hnb)|].
    split; [exact (hss_nat_successor M classic HM r c Hr Hrc)|].
    right. exists n,r. auto.
Qed.

Theorem hnf_mul_successor_from_stable M (classic : h_classical) (HM : hs_model M) :
  (forall a b c, hfg_mul M a b c <-> hns_mul_lift M (hfg_mul M) a b c) ->
  forall a n b c, hss_successor M n b ->
  (hfg_mul M a b c <-> exists r, hfg_mul M a n r /\ hfg_add M r a c).
Proof.
  intros Hstable a n b c Hnb. split.
  - intro H. pose proof (hns_full_mul_naturals M classic HM a b c H) as [Ha [Hb Hc]].
    pose proof (hss_nat_member M classic HM b n Hb (hss_successor_member M HM n b Hnb)) as Hn.
    apply Hstable in H. destruct H as [_ [_ [_ [[Hc0 [Ha0|Hb0]]|[_ [m [r [Hmb [Harc Har]]]]]]]]].
    + exists c. split.
      * apply (proj2 (hnf_mul_left_zero M classic HM a n c Ha0 Hn)), Hc0.
      * apply (proj2 (hnf_add_zero M classic HM c a c Hc Ha0)), hs_model_reflexive, HM.
    + exfalso. exact (Hb0 n (hss_successor_member M HM n b Hnb)).
    + exists r. split; [|exact Harc].
      apply (proj2 (hnf_mul_proper M classic HM a a n m r r
        (hs_model_reflexive M HM a) (hnf_predecessor_unique M classic HM n m b Hn Hnb Hmb)
        (hs_model_reflexive M HM r))). exact Har.
  - intros [r [Har Hrc]].
    destruct (hns_full_mul_naturals M classic HM a n r Har) as [Ha [Hn Hr]].
    destruct (hns_full_add_naturals M classic HM r a c Hrc) as [_ [_ Hc]].
    apply Hstable. unfold hns_mul_lift.
    split; [exact Ha|]. split; [exact (hss_nat_successor M classic HM n b Hn Hnb)|].
    split; [exact Hc|].
    assert (Hcases : hss_empty M a \/ ~ hss_empty M a) by (apply classic; tauto).
    destruct Hcases as [Ha0|Hna].
    + left. split; [|now left].
      pose proof (proj1 (hnf_mul_left_zero M classic HM a n r Ha0 Hn) Har) as Hr0.
      pose proof (proj1 (hnf_add_zero M classic HM r a c Hr Ha0) Hrc) as Ecr.
      exact (hnf_empty_proper M classic HM r c (hs_model_symmetric M HM c r Ecr) Hr0).
    + right. split; [exact Hna|]. exists n,r. auto.
Qed.

Theorem hnf_exp_successor_from_stable M (classic : h_classical) (HM : hs_model M) :
  (forall b c, hfg_exp M b c <-> hns_exp_lift M (hfg_exp M) b c) ->
  forall n b c, hss_successor M n b ->
  (hfg_exp M b c <-> exists r, hfg_exp M n r /\ hfg_add M r r c).
Proof.
  intros Hstable n b c Hnb. split.
  - intro H. pose proof (hns_full_exp_naturals M classic HM b c H) as [Hb _].
    pose proof (hss_nat_member M classic HM b n Hb (hss_successor_member M HM n b Hnb)) as Hn.
    apply Hstable in H. destruct H as [_ [_ [[Hb0 _]|[m [r [Hmb [Hrr Hmr]]]]]]].
    + exfalso. exact (Hb0 n (hss_successor_member M HM n b Hnb)).
    + exists r. split; [|exact Hrr].
      apply (proj2 (hnf_exp_proper M classic HM n m r r
        (hnf_predecessor_unique M classic HM n m b Hn Hnb Hmb)
        (hs_model_reflexive M HM r))). exact Hmr.
  - intros [r [Hnr Hrr]].
    destruct (hns_full_exp_naturals M classic HM n r Hnr) as [Hn Hr].
    destruct (hns_full_add_naturals M classic HM r r c Hrr) as [_ [_ Hc]].
    apply Hstable. unfold hns_exp_lift.
    split; [exact (hss_nat_successor M classic HM n b Hn Hnb)|]. split; [exact Hc|].
    right. exists n,r. auto.
Qed.

Print Assumptions hnf_finite_stable.
Print Assumptions hnf_add_successor_from_stable.
Print Assumptions hnf_mul_successor_from_stable.
Print Assumptions hnf_exp_successor_from_stable.

Theorem hnf_add_stabilization M (classic : h_classical) (HM : hs_model M) :
  (forall a b c, hnf_add_stage M 0 a b c -> hnf_add_stage M 1 a b c) ->
  (forall a b c, hnf_add_stage M 1 a b c -> hss_rank_margin M 5 c ->
    hnf_add_stage M 0 a b c) ->
  forall a b c, hfg_add M a b c <-> hns_add_lift M (hfg_add M) a b c.
Proof.
  intros Hup Hcompress a b c.
  set (X := (hs_carrier M * hs_carrier M)%type).
  set (base := fun x : X => hss_nat M a /\ hss_nat M (fst x) /\
    hss_nat M (snd x) /\ hss_empty M (fst x) /\ hs_equality M (snd x) a).
  set (step := fun x y : X => hss_nat M a /\ hss_nat M (fst x) /\
    hss_nat M (snd x) /\ hss_successor M (fst y) (fst x) /\
      hss_successor M (snd y) (snd x)).
  set (R := fun n (x : X) => hnf_add_stage M n a (fst x) (snd x)).
  assert (Hrec : forall n x, R (S n) x <-> hnt_lift X base step (R n) x).
  { intros n [u v]. unfold R. cbn [fst snd]. rewrite (hnf_add_stage_lift M classic HM).
    unfold hns_add_lift, hnt_lift, base, step. cbn [fst snd]. split.
    - intros [Ha [Hu [Hv [[Hz E]|[j [q [Hju [Hqv Hrow]]]]]]]].
      + left. repeat first [assumption | split].
      + right. exists (j,q). cbn [fst snd]. repeat first [assumption | split].
    - intros [[Ha [Hu [Hv [Hz E]]]]|[[j q] [[Ha [Hu [Hv [Hju Hqv]]]] Hrow]]].
      + split; [exact Ha|]. split; [exact Hu|]. split; [exact Hv|]. now left.
      + split; [exact Ha|]. split; [exact Hu|]. split; [exact Hv|].
        right. exists j,q. auto. }
  assert (Hstage : R 5 (b,c) <-> R 6 (b,c)).
  { transitivity (hnt_lift X base step (R 5) (b,c)).
    - apply (hnf_finite_stable X base step R (fun _ => True)
        (fun n x => hss_rank_margin M n (snd x)) 5 Hrec).
      + intros [u v]. apply hs_model_reflexive. exact HM.
      + intros [u v]. exact (Hup a u v).
      + intros n x Hx. exact I.
      + intros n [u v] [j q] Hstep _ Hd.
        destruct Hstep as [_ [_ [_ [_ Hqv]]]].
        exists v. split; [exact (hss_successor_member M HM q v Hqv)|exact Hd].
      + intros [u v]. exact (Hcompress a u v).
    - symmetry. exact (Hrec 5 (b,c)). }
  change (hnf_add_stage M 5 a b c <-> hnf_add_stage M 6 a b c) in Hstage.
  rewrite (hnf_add_stage5 M a b c), Hstage, (hnf_add_stage_lift M classic HM 5).
  reflexivity.
Qed.

Print Assumptions hnf_add_stabilization.

Theorem hnf_add_seed_denote M (classic : h_classical) (HM : hs_model M) a b c :
  hnf_add_stage M 0 a b c <->
    hss_nat M a /\ hss_nat M b /\ hss_nat M c /\ hna_interior M a b c.
Proof.
  unfold hnf_add_stage, hs_template_denote. cbn [hns_add_stage_template].
  unfold hns_add_seed_template.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  apply hna_interior_formula_denote; assumption.
Qed.

Theorem hnf_add_stage_naturals M (classic : h_classical) (HM : hs_model M) n a b c :
  hnf_add_stage M n a b c -> hss_nat M a /\ hss_nat M b /\ hss_nat M c.
Proof.
  destruct n as [|n].
  - rewrite (hnf_add_seed_denote M classic HM). tauto.
  - rewrite (hnf_add_stage_lift M classic HM). unfold hns_add_lift. tauto.
Qed.

Theorem hnf_ordinal_subset_successor M (classic : h_classical) (HM : hs_model M) a b c :
  hss_ordinal M a -> hss_ordinal M b -> hss_subset M a b ->
  hss_successor M b c -> hs_membership M a c.
Proof.
  intros Ha Hb Hab Hbc. apply Hbc.
  destruct (hn_ordinal_subset_le M classic HM a b Ha Hb Hab); auto.
Qed.

Theorem hnf_add_stage_bounds M (classic : h_classical) (HM : hs_model M) n :
  forall a b c, hnf_add_stage M n a b c -> hss_subset M a c /\ hss_subset M b c.
Proof.
  induction n as [|n IH]; intros a b c H.
  - apply (hnf_add_seed_denote M classic HM) in H as [_ [_ [_ [d [_ [_ [f [Hs Hr]]]]]]]].
    split.
    + exact (hna_spec_left_bound M d f a b c Hs Hr).
    + exact (hna_spec_right_bound M classic HM d f a Hs b c Hr).
  - apply (hnf_add_stage_lift M classic HM) in H as [Ha [Hb [Hc [[Hz E]|[j [q [Hjb [Hqc Hr]]]]]]]].
    + split.
      * intros x Hx. exact (proj2 (hs_model_membership_congruent M classic HM x x c a
          (hs_model_reflexive M HM x) E) Hx).
      * intros x Hx. exfalso. exact (Hz x Hx).
    + destruct (IH a j q Hr) as [Haq Hjq].
      destruct (hnf_add_stage_naturals M classic HM n a j q Hr) as [_ [Hj Hq]].
      assert (Hjc : hs_membership M j c).
      { exact (hnf_ordinal_subset_successor M classic HM j q c (proj1 Hj) (proj1 Hq) Hjq Hqc). }
      split.
      * intros x Hx. apply Hqc. right. now apply Haq.
      * intros x Hx. apply Hjb in Hx as [Exj|Hxj].
        -- exact (proj2 (hs_model_membership_congruent M classic HM x j c c Exj
             (hs_model_reflexive M HM c)) Hjc).
        -- apply Hqc. right. now apply Hjq.
Qed.

Theorem hnf_add_bounds M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_add M a b c -> hss_subset M a c /\ hss_subset M b c.
Proof. rewrite hnf_add_stage5. exact (hnf_add_stage_bounds M classic HM 5 a b c). Qed.

Theorem hnf_add_strict_left M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_add M a b c -> ~ hss_empty M b -> hs_membership M a c.
Proof.
  rewrite hnf_add_stage5, (hnf_add_stage_lift M classic HM 4).
  intros [Ha [Hb [Hc [[Hz _]|[j [q [Hjb [Hqc Hr]]]]]]]] Hnon; [contradiction|].
  destruct (hnf_add_stage_naturals M classic HM 4 a j q Hr) as [_ [_ Hq]].
  apply (hnf_ordinal_subset_successor M classic HM a q c (proj1 Ha) (proj1 Hq)); [|exact Hqc].
  exact (proj1 (hnf_add_stage_bounds M classic HM 4 a j q Hr)).
Qed.

Print Assumptions hnf_add_bounds.
Print Assumptions hnf_add_strict_left.

Theorem hnf_ordinal_subset_in_transitive M (classic : h_classical) (HM : hs_model M) a c d :
  hss_ordinal M a -> hss_ordinal M c -> hss_subset M a c ->
  hss_transitive M d -> hs_membership M c d -> hs_membership M a d.
Proof.
  intros Ha Hc Hsub Hd Hcd.
  destruct (hn_ordinal_subset_le M classic HM a c Ha Hc Hsub) as [E|Hac].
  - exact (proj2 (hs_model_membership_congruent M classic HM a c d d E
      (hs_model_reflexive M HM d)) Hcd).
  - exact (Hd c Hcd a Hac).
Qed.

Theorem hnf_add_stage_reconstruct M (classic : h_classical) (HM : hs_model M) d f :
  hna_spec M d f -> forall n a b c, hnf_add_stage M n a b c ->
  hs_membership M a d -> hs_membership M b d -> hs_membership M c d -> hnb_rel M f a b c.
Proof.
  intros Hspec n. induction n as [|n IH]; intros a b c H Ha Hb Hc.
  - apply (hnf_add_seed_denote M classic HM) in H as [_ [_ [_ [e [_ [_ [g [Hg Hr]]]]]]]].
    exact (hna_spec_reconstruct M classic HM e d g f a Hg Hspec b c Hr Ha Hb Hc).
  - apply (hnf_add_stage_lift M classic HM) in H as [_ [_ [_ [[Hz E]|[j [q [Hjb [Hqc Hr]]]]]]]].
    + apply (proj2 (hna_spec_zero M classic HM d f a b c Hspec Hz)). auto.
    + apply (proj2 (hna_spec_successor M classic HM d f a j b c Hspec Hjb)).
      split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|]. exists q. split; [|exact Hqc].
      apply (IH a j q Hr Ha).
      * exact (proj1 (proj1 Hspec) b Hb j (hss_successor_member M HM j b Hjb)).
      * exact (proj1 (proj1 Hspec) c Hc q (hss_successor_member M HM q c Hqc)).
Qed.

Theorem hnf_add_reconstruct M (classic : h_classical) (HM : hs_model M) d f a b c :
  hna_spec M d f -> hfg_add M a b c -> hs_membership M c d -> hnb_rel M f a b c.
Proof.
  intros Hspec H Hc.
  destruct (hns_full_add_naturals M classic HM a b c H) as [HaN [HbN HcN]].
  destruct (hnf_add_bounds M classic HM a b c H) as [Hac Hbc].
  apply (hnf_add_stage_reconstruct M classic HM d f Hspec 5 a b c).
  - now apply hnf_add_stage5.
  - exact (hnf_ordinal_subset_in_transitive M classic HM a c d
      (proj1 HaN) (proj1 HcN) Hac (proj1 (proj1 Hspec)) Hc).
  - exact (hnf_ordinal_subset_in_transitive M classic HM b c d
      (proj1 HbN) (proj1 HcN) Hbc (proj1 (proj1 Hspec)) Hc).
  - exact Hc.
Qed.

Theorem hnf_mul_stabilization M (classic : h_classical) (HM : hs_model M) :
  (forall a b c, hnf_mul_stage M 0 a b c -> hnf_mul_stage M 1 a b c) ->
  (forall a b c, hnf_mul_stage M 1 a b c -> hss_rank_margin M 5 c ->
    hnf_mul_stage M 0 a b c) ->
  forall a b c, hfg_mul M a b c <-> hns_mul_lift M (hfg_mul M) a b c.
Proof.
  intros Hup Hcompress a b c.
  set (X := (hs_carrier M * hs_carrier M)%type).
  set (base := fun x : X => hss_nat M a /\ hss_nat M (fst x) /\
    hss_nat M (snd x) /\ hss_empty M (snd x) /\ (hss_empty M a \/ hss_empty M (fst x))).
  set (step := fun x y : X => hss_nat M a /\ hss_nat M (fst x) /\
    hss_nat M (snd x) /\ ~ hss_empty M a /\ hss_successor M (fst y) (fst x) /\
      hfg_add M (snd y) a (snd x)).
  set (R := fun n (x : X) => hnf_mul_stage M n a (fst x) (snd x)).
  assert (Hrec : forall n x, R (S n) x <-> hnt_lift X base step (R n) x).
  { intros n [u v]. unfold R. cbn [fst snd]. rewrite (hnf_mul_stage_lift M classic HM).
    unfold hns_mul_lift, hnt_lift, base, step. cbn [fst snd]. split.
    - intros [Ha [Hu [Hv [[Hz E]|[Hnon [j [q [Hju [Hqv Hrow]]]]]]]]].
      + left. repeat first [assumption | split].
      + right. exists (j,q). cbn [fst snd]. repeat first [assumption | split].
    - intros [[Ha [Hu [Hv [Hz E]]]]|[[j q] [[Ha [Hu [Hv [Hnon [Hju Hqv]]]]] Hrow]]].
      + split; [exact Ha|]. split; [exact Hu|]. split; [exact Hv|]. now left.
      + split; [exact Ha|]. split; [exact Hu|]. split; [exact Hv|].
        right. split; [exact Hnon|]. exists j,q. auto. }
  assert (Hstage : R 5 (b,c) <-> R 6 (b,c)).
  { transitivity (hnt_lift X base step (R 5) (b,c)).
    - apply (hnf_finite_stable X base step R (fun _ => True)
        (fun n x => hss_rank_margin M n (snd x)) 5 Hrec).
      + intros [u v]. apply hs_model_reflexive. exact HM.
      + intros [u v]. exact (Hup a u v).
      + intros n x Hx. exact I.
      + intros n [u v] [j q] Hstep _ Hd.
        destruct Hstep as [_ [_ [_ [Hnon [_ Hqav]]]]].
        exists v. split; [exact (hnf_add_strict_left M classic HM q a v Hqav Hnon)|exact Hd].
      + intros [u v]. exact (Hcompress a u v).
    - symmetry. exact (Hrec 5 (b,c)). }
  change (hnf_mul_stage M 5 a b c <-> hnf_mul_stage M 6 a b c) in Hstage.
  rewrite (hnf_mul_stage5 M a b c), Hstage, (hnf_mul_stage_lift M classic HM 5).
  reflexivity.
Qed.

Theorem hnf_exp_stabilization M (classic : h_classical) (HM : hs_model M) :
  (forall b c, hnf_exp_stage M 0 b c -> hnf_exp_stage M 1 b c) ->
  (forall n b c, hnf_exp_stage M n b c -> ~ hss_empty M c) ->
  (forall b c, hnf_exp_stage M 1 b c -> hss_rank_margin M 5 c ->
    hnf_exp_stage M 0 b c) ->
  forall b c, hfg_exp M b c <-> hns_exp_lift M (hfg_exp M) b c.
Proof.
  intros Hup Hpositive Hcompress b c.
  set (X := (hs_carrier M * hs_carrier M)%type).
  set (base := fun x : X => hss_nat M (fst x) /\ hss_nat M (snd x) /\
    hss_empty M (fst x) /\ hfg_one M (snd x)).
  set (step := fun x y : X => hss_nat M (fst x) /\ hss_nat M (snd x) /\
    hss_successor M (fst y) (fst x) /\ hfg_add M (snd y) (snd y) (snd x)).
  set (R := fun n (x : X) => hnf_exp_stage M n (fst x) (snd x)).
  assert (Hrec : forall n x, R (S n) x <-> hnt_lift X base step (R n) x).
  { intros n [u v]. unfold R. cbn [fst snd]. rewrite (hnf_exp_stage_lift M classic HM).
    unfold hns_exp_lift, hnt_lift, base, step. cbn [fst snd]. split.
    - intros [Hu [Hv [[Hz E]|[j [q [Hju [Hqv Hrow]]]]]]].
      + left. repeat first [assumption | split].
      + right. exists (j,q). cbn [fst snd]. repeat first [assumption | split].
    - intros [[Hu [Hv [Hz E]]]|[[j q] [[Hu [Hv [Hju Hqv]]] Hrow]]].
      + split; [exact Hu|]. split; [exact Hv|]. now left.
      + split; [exact Hu|]. split; [exact Hv|]. right. exists j,q. auto. }
  assert (Hstage : R 5 (b,c) <-> R 6 (b,c)).
  { transitivity (hnt_lift X base step (R 5) (b,c)).
    - apply (hnf_finite_stable X base step R (fun x => ~ hss_empty M (snd x))
        (fun n x => hss_rank_margin M n (snd x)) 5 Hrec).
      + intros [u v]. apply hs_model_reflexive. exact HM.
      + intros [u v]. exact (Hup u v).
      + intros n [u v]. exact (Hpositive n u v).
      + intros n [u v] [j q] Hstep Hnon Hd.
        destruct Hstep as [_ [_ [_ Hqqv]]].
        exists v. split; [exact (hnf_add_strict_left M classic HM q q v Hqqv Hnon)|exact Hd].
      + intros [u v]. exact (Hcompress u v).
    - symmetry. exact (Hrec 5 (b,c)). }
  change (hnf_exp_stage M 5 b c <-> hnf_exp_stage M 6 b c) in Hstage.
  rewrite (hnf_exp_stage5 M b c), Hstage, (hnf_exp_stage_lift M classic HM 5).
  reflexivity.
Qed.

Print Assumptions hnf_add_reconstruct.
Print Assumptions hnf_mul_stabilization.
Print Assumptions hnf_exp_stabilization.

Theorem hnf_add_lift_congr M (p q : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop) :
  (forall a b c, p a b c <-> q a b c) -> forall a b c,
  hns_add_lift M p a b c <-> hns_add_lift M q a b c.
Proof.
  intros H a b c. unfold hns_add_lift. setoid_rewrite H. reflexivity.
Qed.

Theorem hnf_add_stable M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_add M a b c <-> hns_add_lift M (hfg_add M) a b c.
Proof.
  assert (Hseed : forall a b c, hnf_add_stage M 0 a b c <-> hna_seed M a b c).
  { intros x y z. exact (hnf_add_seed_denote M classic HM x y z). }
  apply (hnf_add_stabilization M classic HM).
  - intros x y z H. apply (proj2 (hnf_add_stage_lift M classic HM 0 x y z)).
    apply (proj2 (hnf_add_lift_congr M _ _ Hseed x y z)).
    apply (hna_seed_up M classic HM x y z), (proj1 (Hseed x y z)), H.
  - intros x y z H Hmargin. apply (proj2 (Hseed x y z)).
    apply (hna_seed_compress M classic HM x y z); [|exact Hmargin].
    apply (proj1 (hnf_add_lift_congr M _ _ Hseed x y z)).
    exact (proj1 (hnf_add_stage_lift M classic HM 0 x y z) H).
Qed.

Theorem hnf_add_successor M (classic : h_classical) (HM : hs_model M) a n b c :
  hss_successor M n b ->
  (hfg_add M a b c <-> exists r, hfg_add M a n r /\ hss_successor M r c).
Proof. exact (hnf_add_successor_from_stable M classic HM (hnf_add_stable M classic HM) a n b c). Qed.

Print Assumptions hnf_add_stable.
Print Assumptions hnf_add_successor.
