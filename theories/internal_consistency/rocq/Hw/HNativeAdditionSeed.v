(** Interior addition is closed under the five-level top extension when its
    output has five membership margins.  The existing full-NAT syntax is used
    only as syntax; all graph facts below come from the native construction. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs HNativeAdditionBase
  HNativeAddition HNativeAdditionSyntax HNativeAdditionLaws HNativeFullNatSyntax.
Unset Implicit Arguments.

Definition hna_seed M a b c := hss_nat M a /\ hss_nat M b /\ hss_nat M c /\
  hna_interior M a b c.

Theorem hn_subset_member_ordinal M (classic : h_classical) (HM : hs_model M) a b c :
  hss_ordinal M a -> hss_ordinal M b -> hss_transitive M c ->
  hss_subset M a b -> hs_membership M b c -> hs_membership M a c.
Proof.
  intros Ha Hb Hc Hab Hbc. destruct (hn_ordinal_subset_le M classic HM a b Ha Hb Hab) as [E|H].
  - apply (proj2 (hs_model_membership_congruent M classic HM a b c c E
      (hs_model_reflexive M HM c))). exact Hbc.
  - exact (Hc b Hbc a H).
Qed.

Theorem hn_empty_member_ordinal M (classic : h_classical) (HM : hs_model M) e a d :
  hss_empty M e -> hss_ordinal M d -> hs_membership M a d -> hs_membership M e d.
Proof.
  intros He Hd Ha. apply (hn_subset_member_ordinal M classic HM e a d).
  - split; intros x Hx; exfalso; exact (He x Hx).
  - exact (hn_ordinal_member M d a Hd Ha).
  - exact (proj1 Hd).
  - intros x Hx. exfalso. exact (He x Hx).
  - exact Ha.
Qed.

Theorem hna_interior_functional M (classic : h_classical) (HM : hs_model M) a b c v :
  hna_interior M a b c -> hna_interior M a b v -> hs_equality M c v.
Proof.
  intros [d [_ [_ [f [Hf Hc]]]]] [e [_ [_ [g [Hg Hv]]]]].
  exact (hna_spec_agreement M classic HM d e f g a b c v Hf Hg Hc Hv).
Qed.

Theorem hna_interior_bounds M (classic : h_classical) (HM : hs_model M) a b c :
  hna_interior M a b c -> hss_subset M a c /\ hss_subset M b c.
Proof.
  intros [d [_ [_ [f [Hf Hc]]]]]. split.
  - exact (hna_spec_left_bound M d f a b c Hf Hc).
  - exact (hna_spec_right_bound M classic HM d f a Hf b c Hc).
Qed.

Theorem hna_interior_zero_value M (classic : h_classical) (HM : hs_model M) a z c :
  hss_empty M z -> hna_interior M a z c -> hs_equality M c a.
Proof.
  intros Hz [d [_ [_ [f [Hf Hc]]]]].
  exact (proj2 (proj2 (proj2 (proj1 (hna_spec_zero M classic HM d f a z c Hf Hz) Hc)))).
Qed.

Theorem hna_interior_zero_room M (classic : h_classical) (HM : hs_model M) a z c :
  hss_nat M c -> hss_empty M z -> hs_equality M c a -> hss_rank_margin M 5 c ->
  hna_interior M a z c.
Proof.
  intros Hc Hz E Hmargin.
  destruct (hn_nat_rank_room M classic HM 4 c Hc Hmargin) as [d [Hd [Hdm Hcd]]].
  destruct (hna_spec_exists M classic HM d (proj1 Hd) Hdm) as [f Hf].
  exists d. split; [exact (proj1 Hd)|]. split; [exact Hdm|]. exists f.
  split; [exact Hf|]. apply (proj2 (hna_spec_zero M classic HM d f a z c Hf Hz)).
  split.
  - apply (proj1 (hs_model_membership_congruent M classic HM c a d d E
      (hs_model_reflexive M HM d))). exact Hcd.
  - split; [exact (hn_empty_member_ordinal M classic HM z c d Hz (proj1 Hd) Hcd)|].
    auto.
Qed.

Theorem hna_interior_successor_down M (classic : h_classical) (HM : hs_model M) a b s c :
  hss_successor M b s -> hna_interior M a s c ->
  exists r, hna_interior M a b r /\ hss_successor M r c.
Proof.
  intros Hbs [d [Hd [Hdm [f [Hf Hc]]]]].
  destruct (proj2 (proj2 (proj2 (proj1
    (hna_spec_successor M classic HM d f a b s c Hf Hbs) Hc)))) as [r [Hr Hrc]].
  exists r. split; [exists d; split; [exact Hd|]; split; [exact Hdm|]; exists f; auto|exact Hrc].
Qed.

Lemma hna_successors_subset M (classic : h_classical) (HM : hs_model M) a b c d :
  hss_ordinal M a -> hss_ordinal M c -> hss_subset M a c ->
  hss_successor M a b -> hss_successor M c d -> hss_subset M b d.
Proof.
  intros Ha Hc Hsub Hab Hcd x Hx. apply Hab in Hx as [E|Hx].
  - destruct (hn_ordinal_subset_le M classic HM a c Ha Hc Hsub) as [Eac|Hac].
    + apply Hcd. left. eapply hs_model_transitive; eauto.
    + apply Hcd. right. apply (proj2 (hs_model_membership_congruent M classic HM
        x a c c E (hs_model_reflexive M HM c))). exact Hac.
  - apply Hcd. right. now apply Hsub.
Qed.

Theorem hna_interior_successor_room M (classic : h_classical) (HM : hs_model M) a b s r c :
  hss_nat M a -> hss_nat M b -> hss_nat M r ->
  hss_successor M b s -> hss_successor M r c ->
  hna_interior M a b r -> hss_rank_margin M 5 c -> hna_interior M a s c.
Proof.
  intros Ha Hb Hr Hbs Hrc Hinter Hmargin.
  pose proof (hss_nat_successor M classic HM b s Hb Hbs) as Hs.
  pose proof (hss_nat_successor M classic HM r c Hr Hrc) as Hc.
  destruct (hna_interior_bounds M classic HM a b r Hinter) as [Har Hbr].
  destruct (hn_nat_rank_room M classic HM 4 c Hc Hmargin) as [e [He [Hem Hce]]].
  pose proof (hss_successor_member M HM r c Hrc) as Hrcmem.
  assert (Hre : hs_membership M r e) by exact (proj1 (proj1 He) c Hce r Hrcmem).
  assert (Hae : hs_membership M a e).
  { exact (hn_subset_member_ordinal M classic HM a r e (proj1 Ha) (proj1 Hr)
      (proj1 (proj1 He)) Har Hre). }
  assert (Hbe : hs_membership M b e).
  { exact (hn_subset_member_ordinal M classic HM b r e (proj1 Hb) (proj1 Hr)
      (proj1 (proj1 He)) Hbr Hre). }
  assert (Hse : hs_membership M s e).
  { apply (hn_subset_member_ordinal M classic HM s c e (proj1 Hs) (proj1 Hc)
      (proj1 (proj1 He))); [|exact Hce].
    exact (hna_successors_subset M classic HM b s r c (proj1 Hb) (proj1 Hr) Hbr Hbs Hrc). }
  destruct (hna_spec_exists M classic HM e (proj1 He) Hem) as [g Hg].
  destruct Hinter as [d [_ [_ [f [Hf Hrow]]]]].
  pose proof (hna_spec_reconstruct M classic HM d e f g a Hf Hg b r Hrow Hae Hbe Hre) as Hgrow.
  exists e. split; [exact (proj1 He)|]. split; [exact Hem|]. exists g. split; [exact Hg|].
  apply (proj2 (hna_spec_successor M classic HM e g a b s c Hg Hbs)).
  split; [exact Hae|]. split; [exact Hse|]. split; [exact Hce|]. exists r. auto.
Qed.

Theorem hna_seed_up M (classic : h_classical) (HM : hs_model M) a b c :
  hna_seed M a b c -> hns_add_lift M (hna_seed M) a b c.
Proof.
  intros [Ha [Hb [Hc Hinter]]]. split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
  destruct (proj2 Hb b (or_intror (hs_model_reflexive M HM b))) as [[n [_ Hnb]]|Hz].
  - destruct (hna_interior_successor_down M classic HM a n b c Hnb Hinter) as [r [Hr Hrc]].
    right. exists n,r. split; [exact Hnb|]. split; [exact Hrc|].
    split; [exact Ha|]. split.
    + apply (hss_nat_member M classic HM b n Hb), (hss_successor_member M HM n b Hnb).
    + split; [apply (hss_nat_member M classic HM c r Hc), (hss_successor_member M HM r c Hrc)|exact Hr].
  - left. split; [exact Hz|exact (hna_interior_zero_value M classic HM a b c Hz Hinter)].
Qed.

Theorem hna_seed_compress M (classic : h_classical) (HM : hs_model M) a b c :
  hns_add_lift M (hna_seed M) a b c -> hss_rank_margin M 5 c -> hna_seed M a b c.
Proof.
  intros [Ha [Hb [Hc Hlift]]] Hmargin.
  split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
  destruct Hlift as [[Hz E]|[n [r [Hnb [Hrc [Han [Hn [Hr Hinter]]]]]]]].
  - exact (hna_interior_zero_room M classic HM a b c Hc Hz E Hmargin).
  - exact (hna_interior_successor_room M classic HM a n b r c Han Hn Hr Hnb Hrc Hinter Hmargin).
Qed.

Print Assumptions hna_interior_successor_room.
Print Assumptions hna_seed_up.
Print Assumptions hna_seed_compress.
