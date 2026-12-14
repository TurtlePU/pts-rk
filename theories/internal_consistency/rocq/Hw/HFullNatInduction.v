(** Formula-indexed induction on every actual H natural ordinal.
    The possible final natural is handled directly. Counterexamples among
    its members form a set by the original definable Separation schema. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidCoreModel HStandardNumerals HNativeLaws.
Unset Implicit Arguments.

Theorem hfn_membership_formula_induction M (classic : h_classical) (HM : hs_model M)
    p rho : formula_wf TH p = true ->
  (forall x, hss_nat M x ->
    (forall y, hs_membership M y x -> hs_formula_denote M (hs_extend M y rho) p) ->
    hs_formula_denote M (hs_extend M x rho) p) ->
  forall x, hss_nat M x -> hs_formula_denote M (hs_extend M x rho) p.
Proof.
  intros Hp Hstep x Hx. apply classic. intro Hnotx.
  assert (Hbad : exists y, hs_membership M y x /\ ~ hs_formula_denote M (hs_extend M y rho) p).
  { apply classic. intro Hnone. apply Hnotx. apply (Hstep x Hx).
    intros y Hy. apply classic. intro Hnoty. apply Hnone. exists y. auto. }
  destruct (hs_model_separation M classic HM x rho (Not p) Hp) as [r Hsep].
  assert (Hspec : forall y, hs_membership M y r <->
    hs_membership M y x /\ ~ hs_formula_denote M (hs_extend M y rho) p).
  { intro y. rewrite Hsep, hss_denote_not. reflexivity. }
  assert (Hnonempty : exists y, hs_membership M y r).
  { destruct Hbad as [y Hy]. exists y. apply Hspec. exact Hy. }
  destruct (hss_model_regularity M classic (hn_regularity_laws classic) HM r Hnonempty)
    as [y [Hyr Hminimal]].
  destruct (proj1 (Hspec y) Hyr) as [Hyx Hnoty].
  apply Hnoty. apply (Hstep y (hss_nat_member M classic HM x y Hx Hyx)).
  intros z Hzy. apply classic. intro Hnotz.
  apply (Hminimal z Hzy). apply Hspec. split; [|exact Hnotz].
  exact (proj1 (proj1 Hx) y Hyx z Hzy).
Qed.

Theorem hfn_natural_formula_induction M (classic : h_classical) (HM : hs_model M)
    p rho : formula_wf TH p = true ->
  (forall e, hss_nat M e -> hss_empty M e -> hs_formula_denote M (hs_extend M e rho) p) ->
  (forall a b, hss_nat M a -> hss_nat M b -> hss_successor M a b ->
    hs_formula_denote M (hs_extend M a rho) p -> hs_formula_denote M (hs_extend M b rho) p) ->
  forall x, hss_nat M x -> hs_formula_denote M (hs_extend M x rho) p.
Proof.
  intros Hp Hbase Hstep. apply (hfn_membership_formula_induction M classic HM p rho Hp).
  intros x Hx Hpred.
  destruct (proj2 Hx x (or_intror (hs_model_reflexive M HM x))) as [[a [_ Hax]]|Hxempty].
  - pose proof (hss_successor_member M HM a x Hax) as Hmem.
    apply (Hstep a x (hss_nat_member M classic HM x a Hx Hmem) Hx Hax), Hpred, Hmem.
  - exact (Hbase x Hx Hxempty).
Qed.

Definition hfn_definable (M : h_setoid_structure) (P : hs_carrier M -> Prop) : Prop :=
  exists p rho, formula_wf TH p = true /\
    forall x, hs_formula_denote M (hs_extend M x rho) p <-> P x.

Theorem hfn_definable_induction M (classic : h_classical) (HM : hs_model M) P :
  hfn_definable M P ->
  (forall e, hss_nat M e -> hss_empty M e -> P e) ->
  (forall a b, hss_nat M a -> hss_nat M b -> hss_successor M a b -> P a -> P b) ->
  forall x, hss_nat M x -> P x.
Proof.
  intros [p [rho [Hp Hdenote]]] Hbase Hstep x Hx.
  apply (proj1 (Hdenote x)).
  apply (hfn_natural_formula_induction M classic HM p rho Hp).
  - intros e He He0. apply (proj2 (Hdenote e)), Hbase; assumption.
  - intros a b Ha Hb Hab Hpa. apply (proj2 (Hdenote b)).
    apply (Hstep a b Ha Hb Hab), (proj1 (Hdenote a)), Hpa.
  - exact Hx.
Qed.

Print Assumptions hfn_membership_formula_induction.
Print Assumptions hfn_natural_formula_induction.
Print Assumptions hfn_definable_induction.
