(** Set-sized powerset windows follow from the exact finite membership margin.
    No unbounded powerset operation or choice of witnesses is assumed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeOrdinals.
Unset Implicit Arguments.

Theorem hn_pow_exists_bounded M (classic : h_classical) (HM : hs_model M) a b :
  hs_membership M a b -> exists p,
  hss_pow M a p /\ hss_subset M p (hs_hierarchy M b).
Proof.
  intro Hab.
  destruct (hs_model_separation M classic HM (hs_hierarchy M b) (fun _ => a)
    (subset (Var 0) (Var 1)) eq_refl) as [p Hp].
  assert (Hspec : forall x, hs_membership M x p <->
    hs_membership M x (hs_hierarchy M b) /\ hss_subset M x a).
  { intro x. rewrite Hp, hss_subset_denote. reflexivity. }
  exists p. split.
  - intro x. rewrite Hspec. split; [tauto|]. intro Hxa. split; [|exact Hxa].
    eapply hn_member_subset_in_v; eauto.
  - intros x Hx. exact (proj1 (proj1 (Hspec x) Hx)).
Qed.

Theorem hn_rank_margin_pow_exists M (classic : h_classical) (HM : hs_model M) n a :
  hss_rank_margin M (S n) a -> exists p, hss_pow M a p /\ hss_rank_margin M n p.
Proof.
  intros [b [Hab Hb]].
  destruct (hn_pow_exists_bounded M classic HM a b Hab) as [p [Hp Hbound]].
  exists p. split; [exact Hp|].
  apply (hn_rank_margin_subset M classic HM n p (hs_hierarchy M b) Hbound).
  now apply hn_rank_margin_vclosed.
Qed.

Theorem hn_four_powersets M (classic : h_classical) (HM : hs_model M) d :
  hss_rank_margin M 4 d -> exists p q r s,
    hss_pow M d p /\ hss_pow M p q /\ hss_pow M q r /\ hss_pow M r s.
Proof.
  intro Hd.
  destruct (hn_rank_margin_pow_exists M classic HM 3 d Hd) as [p [Hp Hpm]].
  destruct (hn_rank_margin_pow_exists M classic HM 2 p Hpm) as [q [Hq Hqm]].
  destruct (hn_rank_margin_pow_exists M classic HM 1 q Hqm) as [r [Hr Hrm]].
  destruct (hn_rank_margin_pow_exists M classic HM 0 r Hrm) as [s [Hs _]].
  exists p, q, r, s. auto.
Qed.

Print Assumptions hn_rank_margin_pow_exists.
Print Assumptions hn_four_powersets.
