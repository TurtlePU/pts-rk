(** Formula-indexed invariants of a partial natural iteration. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HNativeHierarchy HNativeBoundedGraphs HNativeIteration.
Import ListNotations.
Unset Implicit Arguments.

Definition hni_definable3 M (P : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop) :=
  exists theta rho, formula_wf TH theta = true /\
    forall a b c, hnb_eval3 M rho theta a b c <-> P a b c.

Definition hni_row_template theta :=
  All (All (Imp (h_relation_formula (Var 3) (Var 1) (Var 2) (Var 0))
    (hnb_embed theta [Var 1;Var 2;Var 0] 4))).

Theorem hni_row_language theta : formula_wf TH theta = true ->
  formula_wf TH (hni_row_template theta) = true.
Proof.
  intro H. cbn [hni_row_template formula_wf]. rewrite h_relation_language by reflexivity.
  rewrite hnb_embed_language; [reflexivity|exact H|repeat constructor].
Qed.

Local Opaque h_relation_formula.

Theorem hni_row_denote M (classic : h_classical) rho theta :
  hs_formula_denote M rho (hni_row_template theta) <->
  (forall a c, hnb_rel M (rho 1) a (rho 0) c ->
    hnb_eval3 M (fun n => rho (2+n)) theta a (rho 0) c).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold hni_row_template.
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite hnb_embed3_denote
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law].
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hni_row_induction M (classic : h_classical) (HM : hs_model M)
    rho base step f P : hni_definable3 M P -> hni_forward M rho base step f ->
  (forall a b c, hss_nat M b -> hss_empty M b -> hnb_eval2 M rho base a c -> P a b c) ->
  (forall a b c n q, hss_nat M b -> hss_successor M n b -> hnb_rel M f a n q ->
    hnb_eval4 M rho step a n q c -> P a n q -> P a b c) ->
  forall a b c, hnb_rel M f a b c -> P a b c.
Proof.
  intros [theta [params [Htheta Hdenote]]] Hf Hz Hstep.
  assert (Hall : forall b a c, hnb_rel M f a b c -> P a b c).
  { apply (hn_definable_induction M classic HM
      (fun b => forall a c, hnb_rel M f a b c -> P a b c)).
    - exists (hni_row_template theta), (hs_extend M f params).
      split; [now apply hni_row_language|]. intro b.
      rewrite (hni_row_denote M classic). cbn [hs_extend].
      setoid_rewrite Hdenote. reflexivity.
    - intros b IH a c Hrow. destruct (Hf a b c Hrow) as [Hb [Hbase|Hnext]].
      + exact (Hz a b c Hb (proj1 Hbase) (proj2 Hbase)).
      + destruct Hnext as [n [q [Hnb [Hnq Hvalue]]]].
        apply (Hstep a b c n q Hb Hnb Hnq Hvalue).
        exact (IH n (hss_successor_member M HM n b Hnb) a q Hnq). }
  intros a b c. apply Hall.
Qed.

Theorem hni_bounded_recovery M (classic : h_classical) (HM : hs_model M)
    rho base step rho' base' step' f g e :
  hni_forward M rho base step f -> hni_rec M e rho' base' step' g -> hss_transitive M e ->
  (forall a c, hnb_eval2 M rho base a c -> hnb_eval2 M rho' base' a c) ->
  (forall a n q c, hnb_rel M f a n q -> hnb_eval4 M rho step a n q c ->
    hs_membership M a e -> hs_membership M c e ->
    hs_membership M q e /\ hnb_eval4 M rho' step' a n q c) ->
  forall a b c, hnb_rel M f a b c -> hs_membership M a e ->
    hs_membership M b e -> hs_membership M c e -> hnb_rel M g a b c.
Proof.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  intros Hf Hg He Hbase Hstep.
  apply (hni_row_induction M classic HM rho base step f
    (fun a b c => hs_membership M a e -> hs_membership M b e ->
      hs_membership M c e -> hnb_rel M g a b c)).
  - exists (Imp (mem (Var 0) (Var 3)) (Imp (mem (Var 1) (Var 3))
      (Imp (mem (Var 2) (Var 3)) (h_relation_formula (Var 4) (Var 0) (Var 1) (Var 2))))),
      (fun n => match n with 0 => e | _ => g end).
    split; [reflexivity|]. intros a b c. unfold hnb_eval3.
    repeat setoid_rewrite imp_law.
    rewrite (hnb_relation_formula_denote M classic).
    cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
  - exact Hf.
  - intros a b c Hnat Hempty Hvalue Ha Hb Hc. apply (proj2 (Hg a b c)).
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    split; [exact Hnat|]. left. split; [exact Hempty|now apply Hbase].
  - intros a b c n q Hnat Hsucc Hprev Hvalue IH Ha Hb Hc.
    destruct (Hstep a n q c Hprev Hvalue Ha Hc) as [Hq Hnew].
    apply (proj2 (Hg a b c)).
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hc|].
    split; [exact Hnat|]. right. exists n,q. split; [exact Hsucc|]. split; [|exact Hnew].
    apply IH; [exact Ha| |exact Hq].
    exact (He b Hb n (hss_successor_member M HM n b Hsucc)).
Qed.

Print Assumptions hni_row_induction.
Print Assumptions hni_bounded_recovery.
