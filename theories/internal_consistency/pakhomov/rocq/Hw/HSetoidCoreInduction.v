(** Induction on the external rank core and its natural cut for actual H
    formulas. The proof uses the checked H regularity theorem and H Separation
    on the displayed formula. No induction over arbitrary carrier predicates
    is postulated or derived. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidFiniteRank HSetoidCoreModel.
Unset Implicit Arguments.

Theorem hss_core_nat_formula_induction M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (regularity_laws : h_regularity_laws) : hs_model M ->
  forall p rho, formula_wf TH p = true ->
  (forall e, hss_core_nat M e -> hss_empty M e ->
    hs_formula_denote M (hs_extend M e rho) p) ->
  (forall a b, hss_core_nat M a -> hss_core_nat M b -> hss_successor M a b ->
    hs_formula_denote M (hs_extend M a rho) p ->
    hs_formula_denote M (hs_extend M b rho) p) ->
  forall n, hss_core_nat M n -> hs_formula_denote M (hs_extend M n rho) p.
Proof.
  intros HM p rho Hp Hbase Hstep n Hn. apply classic. intro Hbad.
  destruct (hss_core_nat_successor_exists M classic rank_laws HM n Hn) as [s [Hns Hs]].
  destruct (hs_model_separation M classic HM s rho (Not p) Hp) as [r Hsep].
  assert (Hspec : forall z, hs_membership M z r <-> hs_membership M z s /\
    ~ hs_formula_denote M (hs_extend M z rho) p).
  { intro z. rewrite Hsep, hss_denote_not. reflexivity. }
  assert (Hnr : hs_membership M n r).
  { apply (proj2 (Hspec n)). split; [exact (hss_successor_member M HM n s Hns)|exact Hbad]. }
  destruct (hss_model_regularity M classic regularity_laws HM r (ex_intro _ n Hnr))
    as [y [Hyr Hminimal]].
  destruct (proj1 (Hspec y) Hyr) as [Hys Hnoty].
  pose proof (hss_core_nat_member M classic rank_laws HM y s Hs Hys) as Hy.
  destruct (proj2 (proj1 Hy) y (or_intror (hs_model_reflexive M HM y)))
    as [[x [Hxordinal Hxy]]|Hyempty].
  - pose proof (hss_successor_member M HM x y Hxy) as Hxy_mem.
    pose proof (hss_core_nat_member M classic rank_laws HM x y Hy Hxy_mem) as Hx.
    apply Hnoty. apply (Hstep x y Hx Hy Hxy). apply classic. intro Hnotx.
    apply (Hminimal x Hxy_mem). apply (proj2 (Hspec x)). split; [|exact Hnotx].
    exact (proj1 (proj1 (proj1 Hs)) y Hys x Hxy_mem).
  - exact (Hnoty (Hbase y Hy Hyempty)).
Qed.

Theorem hss_core_membership_formula_induction M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (regularity_laws : h_regularity_laws) : hs_model M ->
  forall p rho, formula_wf TH p = true ->
  (forall a, hss_rank_core M a ->
    (forall b, hs_membership M b a -> hs_formula_denote M (hs_extend M b rho) p) ->
    hs_formula_denote M (hs_extend M a rho) p) ->
  forall a, hss_rank_core M a -> hs_formula_denote M (hs_extend M a rho) p.
Proof.
  intros HM p rho Hp Hstep a [alpha [Halpha Ha]]. apply classic. intro Hbad.
  destruct (hs_model_separation M classic HM (hs_hierarchy M alpha) rho (Not p) Hp)
    as [r Hsep].
  assert (Hspec : forall z, hs_membership M z r <-> hs_membership M z (hs_hierarchy M alpha) /\
    ~ hs_formula_denote M (hs_extend M z rho) p).
  { intro z. rewrite Hsep, hss_denote_not. reflexivity. }
  assert (Har : hs_membership M a r).
  { apply (proj2 (Hspec a)). auto. }
  destruct (hss_model_regularity M classic regularity_laws HM r (ex_intro _ a Har))
    as [y [Hyr Hminimal]].
  destruct (proj1 (Hspec y) Hyr) as [Hy Hnoty].
  apply Hnoty. apply Hstep; [exists alpha; auto|]. intros b Hby. apply classic. intro Hnotb.
  apply (Hminimal b Hby). apply (proj2 (Hspec b)). split; [|exact Hnotb].
  exact (hss_v_transitive M rank_laws HM alpha y Hy b Hby).
Qed.

Print Assumptions hss_core_nat_formula_induction.
Print Assumptions hss_core_membership_formula_induction.
