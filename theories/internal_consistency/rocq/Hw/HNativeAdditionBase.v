(** Definable partial ordinal addition: the forward recurrence and its
    compatibility theorem.  The left argument is fixed while membership
    induction compares the predecessor values of the right argument. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidCardinalSets HNativeHierarchy HNativeOrdinals HNativeBoundedGraphs.
Import ListNotations.
Unset Implicit Arguments.

Definition hna_down M f a b := forall j, hs_membership M j b ->
  exists r, hnb_rel M f a j r.
Definition hna_union M f a b c := forall x, hs_membership M x c <->
  hs_membership M x a \/ exists j r, hs_membership M j b /\
    hnb_rel M f a j r /\ (hs_equality M x r \/ hs_membership M x r).
Definition hna_forward M f := forall a b c, hnb_rel M f a b c ->
  hna_down M f a b /\ hna_union M f a b c.
Definition hna_good M d f := hnb_no_junk M d f /\ hna_forward M f.
Definition hna_sup M d a b c := exists f, hna_good M d f /\ hnb_rel M f a b c.
Definition hna_maximal M d f := forall a b c, hnb_rel M f a b c <-> hna_sup M d a b c.

Definition hna_down_template : formula :=
  All (Imp (mem (Var 0) (Var 3))
    (Ex (h_relation_formula (Var 2) (Var 3) (Var 1) (Var 0)))).
Definition hna_down_formula f a b := h_instance hna_down_template [f;a;b].
Definition hna_union_template : formula :=
  All (Iff (mem (Var 0) (Var 4))
    (Or (mem (Var 0) (Var 2))
      (Ex (Ex (And (mem (Var 1) (Var 5))
        (And (h_relation_formula (Var 3) (Var 4) (Var 1) (Var 0))
          (Or (Eq (Var 2) (Var 0)) (mem (Var 2) (Var 0))))))))).
Definition hna_union_formula f a b c := h_instance hna_union_template [f;a;b;c].
Definition hna_good_template : formula :=
  And (h_graph_no_junk_formula (Var 0) (Var 1))
    (All (All (All (Imp (h_relation_formula (Var 4) (Var 2) (Var 1) (Var 0))
      (And (hna_down_formula (Var 4) (Var 2) (Var 1))
        (hna_union_formula (Var 4) (Var 2) (Var 1) (Var 0))))))).
Definition hna_good_formula d f := h_instance hna_good_template [d;f].
Definition hna_sup_template : formula :=
  Ex (And (hna_good_formula (Var 1) (Var 0))
    (h_relation_formula (Var 0) (Var 2) (Var 3) (Var 4))).
Definition hna_sup_formula d a b c := h_instance hna_sup_template [d;a;b;c].

Theorem hna_templates_language :
  formula_wf TH hna_down_template = true /\ formula_wf TH hna_union_template = true /\
  formula_wf TH hna_good_template = true /\ formula_wf TH hna_sup_template = true.
Proof. repeat split; reflexivity. Qed.

Local Opaque h_relation_formula h_graph_no_junk_formula.

Theorem hna_down_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hna_down_template <-> hna_down M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hna_down_template, hna_down. rewrite hss_denote_all.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_ex M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_down_formula_denote M (classic : h_classical) rho f a b :
  hs_formula_denote M rho (hna_down_formula f a b) <->
  hna_down M (hs_term_denote M rho f) (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hna_down_formula. rewrite hss_instance_denote, (hna_down_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_union_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hna_union_template <->
  hna_union M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold hna_union_template, hna_union. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic).
  repeat setoid_rewrite (hss_denote_or M classic).
  repeat setoid_rewrite (hss_denote_ex M classic).
  repeat setoid_rewrite (hss_denote_and M classic).
  repeat setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_union_formula_denote M (classic : h_classical) rho f a b c :
  hs_formula_denote M rho (hna_union_formula f a b c) <->
  hna_union M (hs_term_denote M rho f) (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hna_union_formula. rewrite hss_instance_denote, (hna_union_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque hna_down_formula hna_union_formula.

Theorem hna_good_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hna_good_template <-> hna_good M (rho 0) (rho 1).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold hna_good_template, hna_good, hna_forward.
  rewrite (hss_denote_and M classic), (hnb_no_junk_formula_denote M classic).
  repeat setoid_rewrite all_law. setoid_rewrite imp_law.
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  setoid_rewrite (hna_down_formula_denote M classic).
  setoid_rewrite (hna_union_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hna_good_formula_denote M (classic : h_classical) rho d f :
  hs_formula_denote M rho (hna_good_formula d f) <->
  hna_good M (hs_term_denote M rho d) (hs_term_denote M rho f).
Proof.
  unfold hna_good_formula. rewrite hss_instance_denote, (hna_good_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque hna_good_formula.

Theorem hna_sup_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hna_sup_template <->
  hna_sup M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold hna_sup_template, hna_sup. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hna_good_formula_denote M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hna_sup_formula_denote M (classic : h_classical) rho d a b c :
  hs_formula_denote M rho (hna_sup_formula d a b c) <->
  hna_sup M (hs_term_denote M rho d) (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hna_sup_formula. rewrite hss_instance_denote, (hna_sup_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_down_proper M (classic : h_classical) (HM : hs_model M) f a a' b b' :
  hs_equality M a a' -> hs_equality M b b' ->
  (hna_down M f a b <-> hna_down M f a' b').
Proof.
  intros Ea Eb. pose proof (hnb_eval3_proper M classic HM (fun _ => hs_default M)
    hna_down_template f f a a' b b' (hs_model_reflexive M HM f) Ea Eb) as H.
  unfold hnb_eval3 in H. now rewrite !(hna_down_template_denote M classic) in H.
Qed.

Theorem hna_union_proper M (classic : h_classical) (HM : hs_model M) f a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hna_union M f a b c <-> hna_union M f a' b' c').
Proof.
  intros Ea Eb Ec. pose proof (hnb_eval4_proper M classic HM (fun _ => hs_default M)
    hna_union_template f f a a' b b' c c' (hs_model_reflexive M HM f) Ea Eb Ec) as H.
  unfold hnb_eval4 in H. now rewrite !(hna_union_template_denote M classic) in H.
Qed.

Theorem hna_union_unique M (classic : h_classical) (HM : hs_model M) f a b c v :
  hna_union M f a b c -> hna_union M f a b v -> hs_equality M c v.
Proof.
  intros Hc Hv. apply (proj2 (hs_model_extensionality M classic HM c v)).
  intro x. specialize (Hc x). specialize (Hv x). tauto.
Qed.

Lemma hna_union_included M (classic : h_classical) (HM : hs_model M) f g a b c v :
  hna_union M f a b c -> hna_union M g a b v -> hna_down M g a b ->
  (forall j, hs_membership M j b -> forall r s,
    hnb_rel M f a j r -> hnb_rel M g a j s -> hs_equality M r s) ->
  hss_subset M c v.
Proof.
  intros Hc Hv Hdown IH x Hx. apply Hv. apply Hc in Hx as [Hxa|[j [r [Hjb [Hjr Hxr]]]]].
  - now left.
  - destruct (Hdown j Hjb) as [s Hjs].
    pose proof (IH j Hjb r s Hjr Hjs) as E.
    right. exists j,s. split; [exact Hjb|]. split; [exact Hjs|].
    destruct Hxr as [Hxr|Hxr].
    + left. eapply hs_model_transitive; eauto.
    + right. apply (proj1 (hs_model_membership_congruent M classic HM x x r s
        (hs_model_reflexive M HM x) E)). exact Hxr.
Qed.

Theorem hna_forward_compatible M (classic : h_classical) (HM : hs_model M) f g a :
  hna_forward M f -> hna_forward M g -> forall b c v,
  hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v.
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  intros Hf Hg.
  apply (hn_definable_induction M classic HM (fun b => forall c v,
    hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v)).
  - exists (All (All (Imp (h_relation_formula (Var 3) (Var 5) (Var 2) (Var 1))
      (Imp (h_relation_formula (Var 4) (Var 5) (Var 2) (Var 0))
        (Eq (Var 1) (Var 0)))))),
      (fun n => match n with 0 => f | 1 => g | _ => a end).
    split; [reflexivity|]. intro b. repeat setoid_rewrite all_law.
    repeat setoid_rewrite imp_law.
    repeat setoid_rewrite (hnb_relation_formula_denote M classic).
    cbn [hs_formula_denote hs_term_denote hs_extend]. reflexivity.
  - intros b IH c v Hc Hv.
    destruct (Hf a b c Hc) as [Hdc Huc]. destruct (Hg a b v Hv) as [Hdv Huv].
    apply (proj2 (hs_model_extensionality M classic HM c v)). intro x. split.
    + apply (hna_union_included M classic HM f g a b c v Huc Huv Hdv IH).
    + apply (hna_union_included M classic HM g f a b v c Huv Huc Hdc).
      intros j Hj r s Hr Hs. apply hs_model_symmetric; [exact HM|].
      exact (IH j Hj s r Hs Hr).
Qed.

Theorem hna_good_compatible M (classic : h_classical) (HM : hs_model M) d e f g a b c v :
  hna_good M d f -> hna_good M e g ->
  hnb_rel M f a b c -> hnb_rel M g a b v -> hs_equality M c v.
Proof.
  intros [_ Hf] [_ Hg]. exact (hna_forward_compatible M classic HM f g a Hf Hg b c v).
Qed.

Theorem hna_local_agreement M f g a b :
  (forall j, hs_membership M j b -> forall r, hnb_rel M f a j r <-> hnb_rel M g a j r) ->
  (hna_down M f a b <-> hna_down M g a b) /\
  (forall c, hna_union M f a b c <-> hna_union M g a b c).
Proof.
  intro H. split.
  - split; intros Hdown j Hj; destruct (Hdown j Hj) as [r Hr]; exists r;
      [apply (proj1 (H j Hj r))|apply (proj2 (H j Hj r))]; exact Hr.
  - intro c. unfold hna_union. split; intros Hu x; specialize (Hu x);
      split; intro Hx.
    + apply Hu in Hx as [Hxa|[j [r [Hjb [Hr Hxr]]]]]; [now left|].
      right. exists j,r. repeat split; try assumption. now apply (proj1 (H j Hjb r)).
    + apply Hu. destruct Hx as [Hxa|[j [r [Hjb [Hr Hxr]]]]]; [now left|].
      right. exists j,r. repeat split; try assumption. now apply (proj2 (H j Hjb r)).
    + apply Hu in Hx as [Hxa|[j [r [Hjb [Hr Hxr]]]]]; [now left|].
      right. exists j,r. repeat split; try assumption. now apply (proj2 (H j Hjb r)).
    + apply Hu. destruct Hx as [Hxa|[j [r [Hjb [Hr Hxr]]]]]; [now left|].
      right. exists j,r. repeat split; try assumption. now apply (proj1 (H j Hjb r)).
Qed.

Print Assumptions hna_good_template_denote.
Print Assumptions hna_forward_compatible.
Print Assumptions hna_good_compatible.
