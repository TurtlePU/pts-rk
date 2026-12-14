(** Constructor, order and transport laws for native bounded ordinal addition.
    Every existence statement retains the required cutoff membership bounds. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs HNativeAdditionBase HNativeAddition.
Unset Implicit Arguments.

Theorem hna_spec_range M (classic : h_classical) (HM : hs_model M) d f a b c :
  hna_spec M d f -> hnb_rel M f a b c ->
  hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d.
Proof.
  intros [_ [Hnj _]] H. exact (hnb_no_junk_range M classic HM d f a b c Hnj H).
Qed.

Theorem hna_spec_ordinal_values M (classic : h_classical) (HM : hs_model M) d f a b c :
  hna_spec M d f -> hnb_rel M f a b c ->
  hss_ordinal M a /\ hss_ordinal M b /\ hss_ordinal M c.
Proof.
  intros Hs H. destruct (hna_spec_range M classic HM d f a b c Hs H) as [Ha [Hb Hc]].
  split; [exact (hn_ordinal_member M d a (proj1 Hs) Ha)|].
  split; [exact (hn_ordinal_member M d b (proj1 Hs) Hb)|].
  exact (hn_ordinal_member M d c (proj1 Hs) Hc).
Qed.

Theorem hna_union_zero M (classic : h_classical) (HM : hs_model M) f a z c :
  hss_empty M z -> (hna_union M f a z c <-> hs_equality M c a).
Proof.
  intro Hz. split.
  - intro Hu. apply (proj2 (hs_model_extensionality M classic HM c a)). intro x. split.
    + intro Hx. apply Hu in Hx as [Hxa|[j [r [Hj _]]]]; [exact Hxa|].
      exfalso. exact (Hz j Hj).
    + intro Hx. apply Hu. now left.
  - intros E x. rewrite (hs_model_membership_congruent M classic HM x x c a
      (hs_model_reflexive M HM x) E). split; [now left|].
    intros [Hx|[j [r [Hj _]]]]; [exact Hx|]. exfalso. exact (Hz j Hj).
Qed.

Theorem hna_spec_zero M (classic : h_classical) (HM : hs_model M) d f a z c :
  hna_spec M d f -> hss_empty M z ->
  (hnb_rel M f a z c <-> hs_membership M a d /\ hs_membership M z d /\
    hs_membership M c d /\ hs_equality M c a).
Proof.
  intros [_ [_ [_ Hr]]] Hz. rewrite (Hr a z c), (hna_union_zero M classic HM f a z c Hz).
  assert (Hd : hna_down M f a z).
  { intros j Hj. exfalso. exact (Hz j Hj). }
  tauto.
Qed.

Theorem hna_successor_union M (classic : h_classical) (HM : hs_model M) f a b s r c :
  hna_forward M f -> hna_functional M f -> hss_successor M b s ->
  hnb_rel M f a b r -> (hna_union M f a s c <-> hss_successor M r c).
Proof.
  intros Hforward Hfun Hsucc Hr.
  pose proof (proj2 (Hforward a b r Hr)) as Hur.
  pose proof (hss_successor_member M HM b s Hsucc) as Hbs.
  assert (E : forall x,
    (hs_membership M x a \/ exists j v, hs_membership M j s /\
      hnb_rel M f a j v /\ (hs_equality M x v \/ hs_membership M x v)) <->
    (hs_equality M x r \/ hs_membership M x r)).
  { intro x. split.
    - intros [Hxa|[j [v [Hjs [Hjv Hxv]]]]].
      + right. apply Hur. now left.
      + apply Hsucc in Hjs as [Ejb|Hjb].
        * assert (Hbv : hnb_rel M f a b v).
          { eapply hnb_rel_proper; [exact classic|exact HM| |exact Ejb| |exact Hjv];
              apply hs_model_reflexive; exact HM. }
          pose proof (Hfun a b v r Hbv Hr) as Evr.
          destruct Hxv as [Exv|Hxv].
          -- left. eapply hs_model_transitive; eauto.
          -- right. apply (proj1 (hs_model_membership_congruent M classic HM x x v r
               (hs_model_reflexive M HM x) Evr)). exact Hxv.
        * right. apply Hur. right. exists j,v. auto.
    - intros [Exr|Hxr].
      + right. exists b,r. auto.
      + apply Hur in Hxr as [Hxa|[j [v [Hjb [Hjv Hxv]]]]]; [now left|].
        right. exists j,v. split; [apply Hsucc; now right|]. auto. }
  unfold hna_union, hss_successor. setoid_rewrite E. reflexivity.
Qed.

Theorem hna_spec_successor M (classic : h_classical) (HM : hs_model M) d f a b s c :
  hna_spec M d f -> hss_successor M b s ->
  (hnb_rel M f a s c <-> hs_membership M a d /\ hs_membership M s d /\
    hs_membership M c d /\ exists r, hnb_rel M f a b r /\ hss_successor M r c).
Proof.
  intros Hspec Hsucc. destruct Hspec as [Hord [Hnj [Hfun Hrec]]].
  assert (Hforward : hna_forward M f).
  { intros x y z H. apply Hrec in H. tauto. }
  pose proof (hss_successor_member M HM b s Hsucc) as Hbs.
  split.
  - intro H. destruct (proj1 (Hrec a s c) H) as [Ha [Hs [Hc [Hd Hu]]]].
    destruct (Hd b Hbs) as [r Hr]. repeat split; try assumption.
    exists r. split; [exact Hr|].
    apply (proj1 (hna_successor_union M classic HM f a b s r c Hforward Hfun Hsucc Hr)), Hu.
  - intros [Ha [Hs [Hc [r [Hr Hrc]]]]]. apply (proj2 (Hrec a s c)).
    split; [exact Ha|]. split; [exact Hs|]. split; [exact Hc|]. split.
    + intros j Hj. apply Hsucc in Hj as [E|Hj].
      * exists r. eapply hnb_rel_proper; [exact classic|exact HM| | | |exact Hr];
          try (apply hs_model_reflexive; exact HM).
        now apply hs_model_symmetric.
      * exact (proj1 (Hforward a b r Hr) j Hj).
    + apply (proj2 (hna_successor_union M classic HM f a b s r c Hforward Hfun Hsucc Hr)), Hrc.
Qed.

Theorem hna_spec_left_bound M d f a b c : hna_spec M d f -> hnb_rel M f a b c ->
  hss_subset M a c.
Proof.
  intros Hs H x Hx. apply (proj2 (proj2 (hna_spec_good M d f Hs) a b c H) x). now left.
Qed.

Theorem hna_spec_predecessor M (classic : h_classical) (HM : hs_model M) d f a b c j :
  hna_spec M d f -> hnb_rel M f a b c -> hs_membership M j b ->
  exists r, hnb_rel M f a j r /\ hs_membership M r c.
Proof.
  intros Hs H Hj. destruct (proj2 (hna_spec_good M d f Hs) a b c H) as [Hd Hu].
  destruct (Hd j Hj) as [r Hr]. exists r. split; [exact Hr|].
  apply Hu. right. exists j,r. split; [exact Hj|]. split; [exact Hr|].
  left. apply hs_model_reflexive. exact HM.
Qed.

Theorem hn_ordinal_subset_le M (classic : h_classical) (HM : hs_model M) a b :
  hss_ordinal M a -> hss_ordinal M b -> hss_subset M a b ->
  hs_equality M a b \/ hs_membership M a b.
Proof.
  intros Ha Hb Hab. destruct (hn_ordinal_trichotomy M classic HM a b Ha Hb)
    as [H|[E|H]]; [now right|now left|].
  exfalso. apply (hn_no_self_membership M classic HM b), Hab, H.
Qed.

Local Opaque h_relation_formula.

Theorem hna_spec_right_bound M (classic : h_classical) (HM : hs_model M) d f a :
  hna_spec M d f -> forall b c, hnb_rel M f a b c -> hss_subset M b c.
Proof.
  intro Hspec. apply (hn_definable_induction M classic HM
    (fun b => forall c, hnb_rel M f a b c -> hss_subset M b c)).
  - exists (All (Imp (h_relation_formula (Var 2) (Var 3) (Var 1) (Var 0))
      (subset (Var 1) (Var 0)))), (fun n => match n with 0 => f | _ => a end).
    split; [reflexivity|]. intro b. rewrite hss_denote_all.
    setoid_rewrite hss_denote_imp. setoid_rewrite (hnb_relation_formula_denote M classic).
    setoid_rewrite hss_subset_denote. cbn [hs_term_denote hs_extend]. reflexivity.
  - intros b IH c Hsum j Hj.
    destruct (hna_spec_predecessor M classic HM d f a b c j Hspec Hsum Hj)
      as [r [Hr Hrc]].
    destruct (hna_spec_ordinal_values M classic HM d f a j r Hspec Hr)
      as [_ [HjO HrO]].
    pose proof (hn_ordinal_subset_le M classic HM j r HjO HrO (IH j Hj r Hr)) as Hjr.
    apply (proj2 (proj2 (hna_spec_good M d f Hspec) a b c Hsum) j).
    right. exists j,r. auto.
Qed.

Theorem hna_spec_strict_left M (classic : h_classical) (HM : hs_model M) d f a b c :
  hna_spec M d f -> hnb_rel M f a b c -> ~ hss_empty M b -> hs_membership M a c.
Proof.
  intros Hspec Hsum Hnonzero.
  assert (Hnonempty : exists j, hs_membership M j b).
  { apply classic. intro Hnone. apply Hnonzero. intros j Hj. apply Hnone. exists j. exact Hj. }
  destruct Hnonempty as [j Hj].
  destruct (hna_spec_predecessor M classic HM d f a b c j Hspec Hsum Hj) as [r [Hr Hrc]].
  destruct (hna_spec_ordinal_values M classic HM d f a j r Hspec Hr) as [Ha [_ HrO]].
  destruct (hn_ordinal_subset_le M classic HM a r Ha HrO
    (hna_spec_left_bound M d f a j r Hspec Hr)) as [E|Har].
  - apply (proj2 (hs_model_membership_congruent M classic HM a r c c E
      (hs_model_reflexive M HM c))). exact Hrc.
  - pose proof (proj2 (proj2 (hna_spec_ordinal_values M classic HM d f a b c Hspec Hsum))) as Hc.
    exact (proj1 Hc r Hrc a Har).
Qed.

Theorem hna_spec_reconstruct M (classic : h_classical) (HM : hs_model M) d e f g a :
  hna_spec M d f -> hna_spec M e g -> forall b c,
  hnb_rel M f a b c -> hs_membership M a e -> hs_membership M b e ->
  hs_membership M c e -> hnb_rel M g a b c.
Proof.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  intros Hf Hg. apply (hn_definable_induction M classic HM (fun b => forall c,
    hnb_rel M f a b c -> hs_membership M a e -> hs_membership M b e ->
    hs_membership M c e -> hnb_rel M g a b c)).
  - exists (All (Imp (h_relation_formula (Var 2) (Var 4) (Var 1) (Var 0))
      (Imp (mem (Var 4) (Var 5)) (Imp (mem (Var 1) (Var 5))
        (Imp (mem (Var 0) (Var 5))
          (h_relation_formula (Var 3) (Var 4) (Var 1) (Var 0))))))),
      (fun n => match n with 0 => f | 1 => g | 2 => a | _ => e end).
    split; [reflexivity|]. intro b. rewrite hss_denote_all.
    repeat setoid_rewrite imp_law.
    repeat setoid_rewrite (hnb_relation_formula_denote M classic).
    cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
  - intros b IH c Hsum Ha Hb Hc.
    destruct (proj2 (hna_spec_good M d f Hf) a b c Hsum) as [Hdown Hunion].
    assert (Hlocal : forall j, hs_membership M j b -> forall r,
        hnb_rel M f a j r <-> hnb_rel M g a j r).
    { intros j Hj r. split.
      - intro Hr. apply (IH j Hj r Hr Ha).
        + exact (proj1 (proj1 Hg) b Hb j Hj).
        + apply (proj1 (proj1 Hg) c Hc). apply Hunion. right.
          exists j,r. split; [exact Hj|]. split; [exact Hr|].
          left. apply hs_model_reflexive. exact HM.
      - intro Hr. destruct (Hdown j Hj) as [s Hs].
        pose proof (hna_spec_agreement M classic HM d e f g a j s r Hf Hg Hs Hr) as E.
        eapply hnb_rel_proper; [exact classic|exact HM| | |exact E|exact Hs];
          apply hs_model_reflexive; exact HM. }
    destruct (hna_local_agreement M f g a b Hlocal) as [Hd Hu].
    apply (proj2 (proj2 (proj2 (proj2 Hg)) a b c)).
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    split; [now apply Hd|now apply (Hu c)].
Qed.

Theorem hna_spec_nat_output M (classic : h_classical) (HM : hs_model M) d f a :
  hna_spec M d f -> hss_nat M a -> forall b c,
  hss_nat M b -> hnb_rel M f a b c -> hss_nat M c.
Proof.
  intros Hspec Ha. assert (H : forall b, hss_nat M b ->
    forall c, hnb_rel M f a b c -> hss_nat M c).
  { apply (hn_nat_definable_induction M classic HM
      (fun b => forall c, hnb_rel M f a b c -> hss_nat M c)).
    - exists (All (Imp (h_relation_formula (Var 2) (Var 3) (Var 1) (Var 0))
        h_nat_template)), (fun n => match n with 0 => f | _ => a end).
      split; [reflexivity|]. intro b. rewrite hss_denote_all.
      setoid_rewrite hss_denote_imp. setoid_rewrite (hnb_relation_formula_denote M classic).
      setoid_rewrite (hss_nat_template_denote M classic).
      cbn [hs_term_denote hs_extend]. reflexivity.
    - intros z Hz He c Hsum.
      pose proof (proj2 (proj2 (proj2 (proj1 (hna_spec_zero M classic HM d f a z c Hspec He) Hsum)))) as E.
      eapply hss_nat_proper; [exact classic|exact HM| |exact Ha].
      now apply hs_model_symmetric.
    - intros b s Hb Hs Hbs IH c Hsum.
      destruct (proj2 (proj2 (proj2 (proj1
        (hna_spec_successor M classic HM d f a b s c Hspec Hbs) Hsum)))) as [r [Hr Hrc]].
      eapply hss_nat_successor; [exact classic|exact HM|apply IH; exact Hr|exact Hrc]. }
  intros b c Hb Hsum. exact (H b Hb c Hsum).
Qed.

Print Assumptions hna_spec_zero.
Print Assumptions hna_spec_successor.
Print Assumptions hna_spec_predecessor.
Print Assumptions hna_spec_right_bound.
Print Assumptions hna_spec_strict_left.
Print Assumptions hna_spec_reconstruct.
Print Assumptions hna_spec_nat_output.
