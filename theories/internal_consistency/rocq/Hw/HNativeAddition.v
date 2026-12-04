(** Exact bounded ordinal addition by the union of compatible partial graphs.
    Both graph constructions are single instances of first-order Separation
    inside the fourth powerset window. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs HNativeAdditionBase.
Import ListNotations.
Unset Implicit Arguments.

Theorem hna_maximal_exists M (classic : h_classical) (HM : hs_model M) d :
  hss_transitive M d -> hss_rank_margin M 4 d ->
  exists f, hnb_no_junk M d f /\ hna_maximal M d f.
Proof.
  intros Hd Hmargin.
  destruct (hnb_graph_comprehension_margin M classic HM d (fun _ => d)
    (hna_sup_formula (Var 3) (Var 0) (Var 1) (Var 2)) Hd Hmargin eq_refl)
    as [f [Hnj Hrepr]].
  assert (Hspec : forall a b c, hnb_rel M f a b c <->
    hs_membership M a d /\ hs_membership M b d /\ hs_membership M c d /\ hna_sup M d a b c).
  { intros a b c. rewrite (Hrepr a b c). unfold hnb_eval3.
    rewrite (hna_sup_formula_denote M classic). reflexivity. }
  exists f. split; [exact Hnj|]. intros a b c. rewrite (Hspec a b c). split; [tauto|].
  intros Hsup. destruct Hsup as [g [Hg Hrel]].
  pose proof (hnb_no_junk_range M classic HM d g a b c (proj1 Hg) Hrel) as Hrange.
  destruct Hrange as [Ha [Hb Hc]]. repeat split; try assumption.
  exists g. auto.
Qed.

Theorem hna_maximal_good M (classic : h_classical) (HM : hs_model M) d f :
  hnb_no_junk M d f -> hna_maximal M d f -> hna_good M d f.
Proof.
  intros Hnj Hmax. split; [exact Hnj|]. intros a b c Hf.
  destruct (proj1 (Hmax a b c) Hf) as [g [Hg Hgabc]].
  destruct (proj2 Hg a b c Hgabc) as [Hd Hu].
  assert (Hlocal : forall j, hs_membership M j b -> forall r,
      hnb_rel M g a j r <-> hnb_rel M f a j r).
  { intros j Hj r. split.
    - intro Hgr. apply (proj2 (Hmax a j r)). exists g. auto.
    - intro Hfr. destruct (proj1 (Hmax a j r) Hfr) as [h [Hh Hhr]].
      destruct (Hd j Hj) as [s Hgs].
      pose proof (hna_good_compatible M classic HM d d g h a j s r Hg Hh Hgs Hhr) as E.
      eapply hnb_rel_proper; [exact classic|exact HM| | |exact E|exact Hgs];
        apply hs_model_reflexive; exact HM. }
  destruct (hna_local_agreement M g f a b Hlocal) as [Hdown Hunion].
  split; [now apply Hdown|now apply (Hunion c)].
Qed.

Definition hna_extension M f g a b c := forall x y z,
  hnb_rel M g x y z <-> hnb_rel M f x y z \/
    (hs_equality M x a /\ hs_equality M y b /\ hs_equality M z c).

Definition hna_insert_template : formula :=
  Or (h_relation_formula (Var 3) (Var 0) (Var 1) (Var 2))
    (And (Eq (Var 0) (Var 4))
      (And (Eq (Var 1) (Var 5)) (Eq (Var 2) (Var 6)))).

Theorem hna_insert_denote M (classic : h_classical) rho x y z :
  hnb_eval3 M rho hna_insert_template x y z <->
  hnb_rel M (rho 0) x y z \/
    (hs_equality M x (rho 1) /\ hs_equality M y (rho 2) /\ hs_equality M z (rho 3)).
Proof.
  unfold hnb_eval3, hna_insert_template. rewrite (hss_denote_or M classic).
  rewrite (hnb_relation_formula_denote M classic).
  repeat rewrite (hss_denote_and M classic). reflexivity.
Qed.

Theorem hna_extension_exists M (classic : h_classical) (HM : hs_model M) d f a b c :
  hss_transitive M d -> hss_rank_margin M 4 d -> hnb_no_junk M d f ->
  hs_membership M a d -> hs_membership M b d -> hs_membership M c d ->
  exists g, hnb_no_junk M d g /\ hna_extension M f g a b c.
Proof.
  intros Hd Hmargin Hnj Ha Hb Hc.
  destruct (hnb_graph_comprehension_margin M classic HM d
    (fun n => match n with 0 => f | 1 => a | 2 => b | _ => c end)
    hna_insert_template Hd Hmargin eq_refl) as [g [Hng Hrepr]].
  exists g. split; [exact Hng|]. intros x y z.
  rewrite (Hrepr x y z), (hna_insert_denote M classic). cbn. split; [tauto|].
  intro H. assert (Hrange : hs_membership M x d /\ hs_membership M y d /\ hs_membership M z d).
  { destruct H as [Hf|[Ex [Ey Ez]]].
    - exact (hnb_no_junk_range M classic HM d f x y z Hnj Hf).
    - split; [|split].
      + apply (proj2 (hs_model_membership_congruent M classic HM x a d d Ex
          (hs_model_reflexive M HM d))). exact Ha.
      + apply (proj2 (hs_model_membership_congruent M classic HM y b d d Ey
          (hs_model_reflexive M HM d))). exact Hb.
      + apply (proj2 (hs_model_membership_congruent M classic HM z c d d Ez
          (hs_model_reflexive M HM d))). exact Hc. }
  tauto.
Qed.

Lemma hna_extension_defined M (classic : h_classical) (HM : hs_model M) f g a b c x y :
  hna_forward M f -> hna_union M f a b c -> hna_extension M f g a b c ->
  (exists v, hnb_rel M f x y v) -> forall z, hnb_rel M g x y z -> hnb_rel M f x y z.
Proof.
  intros Hf Hu Hext [v Hv] z Hz. apply Hext in Hz as [Hz|[Ex [Ey Ez]]]; [exact Hz|].
  assert (Hav : hnb_rel M f a b v).
  { eapply hnb_rel_proper; [exact classic|exact HM|exact Ex|exact Ey| |exact Hv].
    apply hs_model_reflexive. exact HM. }
  pose proof (hna_union_unique M classic HM f a b v c (proj2 (Hf a b v Hav)) Hu) as Evc.
  assert (Evz : hs_equality M v z).
  { eapply hs_model_transitive; [exact HM|exact Evc|]. now apply hs_model_symmetric. }
  eapply hnb_rel_proper; [exact classic|exact HM| | |exact Evz|exact Hv];
    apply hs_model_reflexive; exact HM.
Qed.

Theorem hna_extension_good M (classic : h_classical) (HM : hs_model M) d f g a b c :
  hna_good M d f -> hnb_no_junk M d g -> hna_extension M f g a b c ->
  hna_down M f a b -> hna_union M f a b c -> hna_good M d g.
Proof.
  intros [_ Hf] Hnj Hext Hd Hu. split; [exact Hnj|].
  assert (Hlower : forall x y z, hnb_rel M f x y z -> hnb_rel M g x y z).
  { intros x y z Hz. apply Hext. now left. }
  assert (Hnewlocal : forall j, hs_membership M j b -> forall r,
      hnb_rel M f a j r <-> hnb_rel M g a j r).
  { intros j Hj r. split; [apply Hlower|].
    intro H. apply Hext in H as [H|[_ [E _]]]; [exact H|]. exfalso.
    apply (hn_no_self_membership M classic HM b).
    apply (proj1 (hs_model_membership_congruent M classic HM j b b b E
      (hs_model_reflexive M HM b))). exact Hj. }
  destruct (hna_local_agreement M f g a b Hnewlocal) as [Hnewdown Hnewunion].
  assert (Hnew : hna_down M g a b /\ hna_union M g a b c).
  { split; [now apply Hnewdown|now apply (Hnewunion c)]. }
  intros x y z Hz. apply Hext in Hz as [Hz|[Ex [Ey Ez]]].
  - destruct (Hf x y z Hz) as [Hdy Huy].
    assert (Hlocal : forall j, hs_membership M j y -> forall r,
        hnb_rel M f x j r <-> hnb_rel M g x j r).
    { intros j Hj r. split; [apply Hlower|].
      apply (hna_extension_defined M classic HM f g a b c x j Hf Hu Hext (Hdy j Hj)). }
    destruct (hna_local_agreement M f g x y Hlocal) as [Hdown Hunion].
    split; [now apply Hdown|now apply (Hunion z)].
  - split.
    + apply (proj2 (hna_down_proper M classic HM g x a y b Ex Ey)), (proj1 Hnew).
    + apply (proj2 (hna_union_proper M classic HM g x a y b z c Ex Ey Ez)), (proj2 Hnew).
Qed.

Definition hna_functional M f := forall a b c v,
  hnb_rel M f a b c -> hnb_rel M f a b v -> hs_equality M c v.
Definition hna_recursion M d f := forall a b c,
  hnb_rel M f a b c <-> hs_membership M a d /\ hs_membership M b d /\
    hs_membership M c d /\ hna_down M f a b /\ hna_union M f a b c.
Definition hna_spec M d f := hss_ordinal M d /\ hnb_no_junk M d f /\
  hna_functional M f /\ hna_recursion M d f.

Theorem hna_maximal_recursion M (classic : h_classical) (HM : hs_model M) d f :
  hss_transitive M d -> hss_rank_margin M 4 d ->
  hnb_no_junk M d f -> hna_maximal M d f -> hna_recursion M d f.
Proof.
  intros Hd Hmargin Hnj Hmax.
  pose proof (hna_maximal_good M classic HM d f Hnj Hmax) as Hgood.
  intros a b c. split.
  - intro Hrel. destruct (hnb_no_junk_range M classic HM d f a b c Hnj Hrel)
      as [Ha [Hb Hc]]. destruct (proj2 Hgood a b c Hrel) as [Hdown Hunion]. auto.
  - intros [Ha [Hb [Hc [Hdown Hunion]]]].
    destruct (hna_extension_exists M classic HM d f a b c Hd Hmargin Hnj Ha Hb Hc)
      as [g [Hng Hext]].
    apply (proj2 (Hmax a b c)). exists g. split.
    + exact (hna_extension_good M classic HM d f g a b c Hgood Hng Hext Hdown Hunion).
    + apply Hext. right. repeat split; apply hs_model_reflexive; exact HM.
Qed.

Theorem hna_spec_exists M (classic : h_classical) (HM : hs_model M) d :
  hss_ordinal M d -> hss_rank_margin M 4 d -> exists f, hna_spec M d f.
Proof.
  intros Hd Hmargin.
  destruct (hna_maximal_exists M classic HM d (proj1 Hd) Hmargin) as [f [Hnj Hmax]].
  pose proof (hna_maximal_good M classic HM d f Hnj Hmax) as Hgood.
  exists f. split; [exact Hd|]. split; [exact Hnj|]. split.
  - intros a b c v. exact (hna_good_compatible M classic HM d d f f a b c v Hgood Hgood).
  - exact (hna_maximal_recursion M classic HM d f (proj1 Hd) Hmargin Hnj Hmax).
Qed.

Theorem hna_spec_good M d f : hna_spec M d f -> hna_good M d f.
Proof.
  intros [_ [Hnj [_ Hr]]]. split; [exact Hnj|].
  intros a b c H. apply Hr in H. tauto.
Qed.

Theorem hna_spec_agreement M (classic : h_classical) (HM : hs_model M) d e f g a b c v :
  hna_spec M d f -> hna_spec M e g ->
  hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v.
Proof.
  intros Hf Hg. apply (hna_good_compatible M classic HM d e f g a b c v);
    now apply hna_spec_good.
Qed.

Print Assumptions hna_maximal_good.
Print Assumptions hna_extension_good.
Print Assumptions hna_spec_exists.
Print Assumptions hna_spec_agreement.
