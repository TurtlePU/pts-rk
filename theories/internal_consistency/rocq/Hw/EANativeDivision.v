(** Bounded subtraction and adjacent halves in every original EA model.
    The induction predicates use canonical bounded existentials, so their
    acceptance by the unchanged [delta0b TEA] guard is literal computation. *)
From Hw Require Import Syntax Theories TraceFormulas EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeInduction EANativeModelLaws EANativeOrder EANativeAddition EASumSemantics.
Unset Implicit Arguments.

Theorem ean_add_interval_bounded M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a c : er_order M a c ->
    exists b, er_order M b c /\ er_addition M a b c.
Proof.
  pose (A := er_model_algebra M HM). pose (B := ean_model_base_laws M classic HM).
  assert (H : forall x, er_order M a x -> exists b, er_order M b x /\ er_addition M a b x).
  { apply (ean_definable_induction M classic HM
      (fun x => er_order M a x -> exists b, er_order M b x /\ er_addition M a b x)).
    - exists (Imp (le (Var 1) (Var 0))
        (ean_exists_bounded (Var 1) (Eq (add (Var 2) (Var 0)) (Var 1)))), (fun _ => a).
      split; [reflexivity|]. intro x.
      change ((er_formula_denote M (er_extend M x (fun _ => a)) (le (Var 1) (Var 0)) ->
        er_formula_denote M (er_extend M x (fun _ => a))
          (ean_exists_bounded (Var 1) (Eq (add (Var 2) (Var 0)) (Var 1)))) <->
        (er_order M a x -> exists b, er_order M b x /\ er_addition M a b x)).
      rewrite (ean_le_variables M A), (ean_exists_bounded_denote M classic A).
      setoid_rewrite (ean_le_variables M A). setoid_rewrite (eas_predicate_binary M A).
      reflexivity.
    - intros z Hz Haz. exists z. split; [apply ean_order_reflexive; assumption|].
      apply (proj2 (er_add_zero_iff M A B a z z Hz)), (er_eq_sym M A).
      exact (proj1 (erb_order_zero M B a z Hz) Haz).
    - intros x sx Hsx IH Hasx.
      apply (proj1 (erb_order_successor M B a x sx Hsx)) in Hasx as [Hax|E].
      + destruct (IH Hax) as [b [Hbx Habx]].
        destruct (er_unary_total M A 0 b) as [sb Hsb]. exists sb. split.
        * exact (proj1 (ean_successor_order M classic HM b x sb sx Hsb Hsx) Hbx).
        * exact (proj2 (er_add_successor_iff M A B a b sb x sx Hsb Habx) Hsx).
      + destruct (er_zero_total M A) as [z Hz]. exists z. split.
        * exact (ean_zero_le M classic HM z sx Hz).
        * apply (proj2 (er_add_zero_iff M A B a z sx Hz)). now apply er_eq_sym. }
  exact (H c).
Qed.

Theorem ean_add_interval M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a c : er_order M a c -> exists b, er_addition M a b c.
Proof. intro H. destruct (ean_add_interval_bounded M classic HM a c H) as [b [_ Hb]].
  now exists b. Qed.

Definition ean_half_relation M a q := er_addition M q q a \/
  exists r, er_addition M q q r /\ er_successor M r a.

Lemma ean_eq_left_value M (A : er_algebra M) rho t u x :
  er_term_denote M rho t x ->
  (er_formula_denote M rho (Eq t u) <-> er_term_denote M rho u x).
Proof.
  intro Ht. split.
  - intro E. exact (proj1 (er_equal_term_evaluations M A rho t u E x) Ht).
  - intro Hu. exact (er_eq_same_value M A rho t u x Ht Hu).
Qed.

Theorem ean_half_graph_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho a q av qv :
  er_term_denote M rho a av -> er_term_denote M rho q qv ->
  (er_formula_denote M rho (half_graph_formula a q) <-> ean_half_relation M av qv).
Proof.
  intros Ha Hq. unfold half_graph_formula, ean_half_relation.
  rewrite (er_or_denote M classic), (ean_eq_left_value M A rho a (add q q) av Ha),
    (ean_eq_left_value M A rho a (succ (add q q)) av Ha).
  change ((er_term_denote M rho (add q q) av \/
    exists r, er_term_denote M rho (add q q) r /\ er_successor M r av) <->
    (er_addition M qv qv av \/ exists r, er_addition M qv qv r /\ er_successor M r av)).
  setoid_rewrite (fun z => erv_binary M A rho 0 q q qv qv z Hq Hq). reflexivity.
Qed.

Lemma ean_half_variables M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho i j :
  er_formula_denote M rho (half_graph_formula (Var i) (Var j)) <->
    ean_half_relation M (rho i) (rho j).
Proof. exact (ean_half_graph_denote M classic A rho (Var i) (Var j) (rho i) (rho j)
  (er_var_eval M A rho i) (er_var_eval M A rho j)). Qed.

Theorem ean_half_witness M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a : exists q, er_order M q a /\ ean_half_relation M a q.
Proof.
  pose (A := er_model_algebra M HM). pose (B := ean_model_base_laws M classic HM).
  apply (ean_definable_induction M classic HM
    (fun x => exists q, er_order M q x /\ ean_half_relation M x q)).
  - exists (ean_exists_bounded (Var 1) (half_graph_formula (Var 1) (Var 0))), (fun _ => a).
    split; [reflexivity|]. intro x. rewrite (ean_exists_bounded_denote M classic A).
    setoid_rewrite (ean_le_variables M A). setoid_rewrite (ean_half_variables M classic A).
    reflexivity.
  - intros z Hz. exists z. split; [apply ean_order_reflexive; assumption|].
    left. apply (proj2 (er_add_zero_iff M A B z z z Hz)), (er_eq_refl M A).
  - intros x sx Hsx [q [Hqx [Heven|[r [Hqr Hrx]]]]].
    + exists q. split.
      * apply (proj2 (erb_order_successor M B q x sx Hsx)). now left.
      * right. exists x. auto.
    + destruct (er_unary_total M A 0 q) as [sq Hsq]. exists sq. split.
      * exact (proj1 (ean_successor_order M classic HM q x sq sx Hsq Hsx) Hqx).
      * left. assert (Hsqx : er_addition M sq q x).
        { apply (ean_add_commutative M classic HM q sq x).
          exact (proj2 (er_add_successor_iff M A B q q sq r x Hsq Hqr) Hrx). }
        exact (proj2 (er_add_successor_iff M A B sq q sq x sx Hsq Hsqx) Hsx).
Qed.

Theorem ean_halving M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a : exists q r, er_addition M q r a /\
    (er_equality M q r \/ er_successor M q r).
Proof.
  pose (A := er_model_algebra M HM).
  destruct (ean_half_witness M classic HM a) as [q [_ [Heven|[r [Hqr Hra]]]]].
  - exists q, q. split; [exact Heven|left; apply er_eq_refl, A].
  - destruct (er_unary_total M A 0 q) as [sq Hsq]. exists q, sq. split; [|now right].
    exact (proj2 (er_add_successor_iff M A (ean_model_base_laws M classic HM)
      q q sq r a Hsq Hqr) Hra).
Qed.

Print Assumptions ean_add_interval_bounded.
Print Assumptions ean_add_interval.
Print Assumptions ean_half_graph_denote.
Print Assumptions ean_half_witness.
Print Assumptions ean_halving.
