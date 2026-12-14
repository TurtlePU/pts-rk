(** Handwritten compositional presentation of the existing full-NAT syntax.
    The four universal binders below are the original two [sb] substitutions.
    They are interpreted through model equality, rather than expanded into
    a Hilbert derivation at each occurrence. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation HOrdinalGraphs
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HFullNatGraphs.
Import ListNotations.
Unset Implicit Arguments.

Definition hns_nat a := instantiate1 h_nat_template a.

Definition hns_rec_apply3 (p : formula) (a b c : term) : formula :=
  All (Imp (Eq (Var 0) (ren_term S b))
    (All (Imp (Eq (Var 0) (Var 1))
      (All (Imp (Eq (Var 0) (ren_term (fun x => S (S (S x))) c))
        (All (Imp (Eq (Var 0) (Var 1))
          (h_instance p [ren_term (fun x => S (S (S (S x)))) a; Var 2; Var 0])))))))).

Definition hns_rec_apply2 (p : formula) (b c : term) : formula :=
  All (Imp (Eq (Var 0) (ren_term S b))
    (All (Imp (Eq (Var 0) (Var 1))
      (All (Imp (Eq (Var 0) (ren_term (fun x => S (S (S x))) c))
        (All (Imp (Eq (Var 0) (Var 1))
          (h_instance p [Var 2; Var 0])))))))).

Theorem hns_template3_proper M (classic : h_classical) (HM : hs_model M)
    p a a' b b' c c' :
  hs_equality M a a' -> hs_equality M b b' -> hs_equality M c c' ->
  (hs_template_denote M [a;b;c] p <-> hs_template_denote M [a';b';c'] p).
Proof.
  intros Ha Hb Hc. unfold hs_template_denote.
  apply (hs_formula_denote_proper M classic HM).
  intros [|[|[|i]]]; cbn [hs_slots nth]; try assumption.
  apply hs_model_reflexive. exact HM.
Qed.

Theorem hns_template2_proper M (classic : h_classical) (HM : hs_model M)
    p a a' b b' : hs_equality M a a' -> hs_equality M b b' ->
  (hs_template_denote M [a;b] p <-> hs_template_denote M [a';b'] p).
Proof.
  intros Ha Hb. unfold hs_template_denote.
  apply (hs_formula_denote_proper M classic HM).
  intros [|[|i]]; cbn [hs_slots nth]; try assumption.
  apply hs_model_reflexive. exact HM.
Qed.

Theorem hns_rec_apply3_denote M (classic : h_classical) (HM : hs_model M)
    rho p a b c : scoped 3 p = true ->
  (hs_formula_denote M rho (hns_rec_apply3 p a b c) <->
    hs_template_denote M [hs_term_denote M rho a; hs_term_denote M rho b;
      hs_term_denote M rho c] p).
Proof.
  intro Hp. unfold hns_rec_apply3.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law|progress setoid_rewrite hss_denote_eq].
  setoid_rewrite (hs_instance_slots_denote M _ p
    [ren_term (fun x => S (S (S (S x)))) a;Var 2;Var 0] Hp).
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend hs_term_denote map].
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend].
  split.
  - intro H. exact (H _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)
      _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)).
  - intros H z Hz i Hi w Hw r Hr.
    assert (Ei : hs_equality M (hs_term_denote M rho b) i).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Hi Hz). }
    assert (Er : hs_equality M (hs_term_denote M rho c) r).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Hr Hw). }
    exact (proj1 (hns_template3_proper M classic HM p
      (hs_term_denote M rho a) (hs_term_denote M rho a)
      (hs_term_denote M rho b) i (hs_term_denote M rho c) r
      (hs_model_reflexive M HM _) Ei Er) H).
Qed.

Theorem hns_rec_apply2_denote M (classic : h_classical) (HM : hs_model M)
    rho p b c : scoped 2 p = true ->
  (hs_formula_denote M rho (hns_rec_apply2 p b c) <->
    hs_template_denote M [hs_term_denote M rho b; hs_term_denote M rho c] p).
Proof.
  intro Hp. unfold hns_rec_apply2.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law|progress setoid_rewrite hss_denote_eq].
  setoid_rewrite (hs_instance_slots_denote M _ p [Var 2;Var 0] Hp).
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend hs_term_denote map].
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend].
  split.
  - intro H. exact (H _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)
      _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)).
  - intros H z Hz i Hi w Hw r Hr.
    assert (Ei : hs_equality M (hs_term_denote M rho b) i).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Hi Hz). }
    assert (Er : hs_equality M (hs_term_denote M rho c) r).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Hr Hw). }
    exact (proj1 (hns_template2_proper M classic HM p
      (hs_term_denote M rho b) i (hs_term_denote M rho c) r Ei Er) H).
Qed.

Definition hns_add_seed_template : formula :=
  And (hns_nat (Var 0)) (And (hns_nat (Var 1))
    (And (hns_nat (Var 2)) (h_add_interior_formula (Var 0) (Var 1) (Var 2)))).

Definition hns_add_lift_template (p : formula) : formula :=
  And (hns_nat (Var 0)) (And (hns_nat (Var 1)) (And (hns_nat (Var 2))
    (Or (And (empty (Var 1)) (Eq (Var 2) (Var 0)))
      (Ex (Ex (And (successor (Var 1) (Var 3))
        (And (successor (Var 0) (Var 4))
          (hns_rec_apply3 p (Var 2) (Var 1) (Var 0))))))))).

Fixpoint hns_add_stage_template (n : nat) : formula :=
  match n with
  | 0 => hns_add_seed_template
  | S k => hns_add_lift_template (hns_add_stage_template k)
  end.

Theorem hns_add_exact_syntax : h_full_nat_add_template = hns_add_stage_template 5.
Proof. reflexivity. Qed.

Theorem hns_add_seed_scoped : scoped 3 hns_add_seed_template = true.
Proof. reflexivity. Qed.
Theorem hns_add_lift_scoped p : scoped 3 p = true -> scoped 3 (hns_add_lift_template p) = true.
Proof.
  intro Hp. change (scoped 9 (h_instance p [Var 6;Var 2;Var 0]) = true).
  apply h_instance_scoped; [exact Hp|repeat constructor].
Qed.
Theorem hns_add_stage_scoped n : scoped 3 (hns_add_stage_template n) = true.
Proof. induction n; [exact hns_add_seed_scoped|now apply hns_add_lift_scoped]. Qed.

Print Assumptions hns_rec_apply3_denote.
Print Assumptions hns_rec_apply2_denote.
Print Assumptions hns_add_exact_syntax.

(** The four-variable evaluation used in bounded natural recursion.  Slot
    zero of [p] is the fixed addition graph; slots one through four are the
    left parameter, index, predecessor value, and new value. *)
Definition hns_eval4_fixed (p : formula) (h a b c d : term) : formula :=
  All (Imp (Eq (Var 0) (ren_term S a))
    (All (Imp (Eq (Var 0) (Var 1))
      (All (Imp (Eq (Var 0) (ren_term (fun x => 3 + x) b))
        (All (Imp (Eq (Var 0) (Var 1))
          (All (Imp (Eq (Var 0) (ren_term (fun x => 5 + x) c))
            (All (Imp (Eq (Var 0) (Var 1))
              (All (Imp (Eq (Var 0) (ren_term (fun x => 7 + x) d))
                (All (Imp (Eq (Var 0) (Var 1))
                  (h_instance p [ren_term (fun x => 8 + x) h;
                    Var 6;Var 4;Var 2;Var 0])))))))))))))))).

Definition hns_iter_rec_template (base step : formula) : formula :=
  All (All (All (Iff (h_relation_formula (Var 5) (Var 2) (Var 1) (Var 0))
    (And (mem (Var 2) (Var 3)) (And (mem (Var 1) (Var 3))
      (And (mem (Var 0) (Var 3)) (And (hns_nat (Var 1))
        (Or (And (empty (Var 1)) (hns_rec_apply2 base (Var 2) (Var 0)))
          (Ex (Ex (And (successor (Var 1) (Var 3))
            (And (h_relation_formula (Var 7) (Var 4) (Var 1) (Var 0))
              (hns_eval4_fixed step (Var 6) (Var 4) (Var 1) (Var 0) (Var 2)))))))))))))).

Definition hns_mul_base_template := empty (Var 1).
Definition hns_exp_base_template := h_full_nat_one_formula (Var 1).
Definition hns_mul_step_template := h_relation_formula (Var 0) (Var 3) (Var 1) (Var 4).
Definition hns_exp_step_template := h_relation_formula (Var 0) (Var 3) (Var 3) (Var 4).

Definition hns_mul_spec_formula d h f :=
  And (h_add_spec_formula d h) (And (h_graph_no_junk_formula d f)
    (And (h_graph_functional_formula f)
      (h_instance (hns_iter_rec_template hns_mul_base_template hns_mul_step_template) [d;h;f]))).
Definition hns_exp_spec_formula d h f :=
  And (h_add_spec_formula d h) (And (h_graph_no_junk_formula d f)
    (And (h_graph_functional_formula f)
      (h_instance (hns_iter_rec_template hns_exp_base_template hns_exp_step_template) [d;h;f]))).

Definition hns_mul_interior_template : formula :=
  Ex (And (instantiate1 h_ordinal_template (Var 0))
    (And (instantiate1 (h_rank_margin_template 4) (Var 0))
      (Ex (Ex (And (hns_mul_spec_formula (Var 2) (Var 1) (Var 0))
        (h_relation_formula (Var 0) (Var 3) (Var 4) (Var 5))))))).
Definition hns_exp_interior_template : formula :=
  Ex (And (instantiate1 h_ordinal_template (Var 0))
    (And (instantiate1 (h_rank_margin_template 4) (Var 0))
      (Ex (Ex (And (hns_exp_spec_formula (Var 2) (Var 1) (Var 0))
        (h_relation_formula (Var 0) (Var 3) (Var 3) (Var 4))))))).

Definition hns_mul_seed_template : formula :=
  And (hns_nat (Var 0)) (And (hns_nat (Var 1)) (And (hns_nat (Var 2))
    (Or (And (empty (Var 2)) (Or (empty (Var 0)) (empty (Var 1))))
      hns_mul_interior_template))).
Definition hns_mul_lift_template (p : formula) : formula :=
  And (hns_nat (Var 0)) (And (hns_nat (Var 1)) (And (hns_nat (Var 2))
    (Or (And (empty (Var 2)) (Or (empty (Var 0)) (empty (Var 1))))
      (And (Not (empty (Var 0)))
        (Ex (Ex (And (successor (Var 1) (Var 3))
          (And (h_full_nat_add_formula (Var 0) (Var 2) (Var 4))
            (hns_rec_apply3 p (Var 2) (Var 1) (Var 0)))))))))).
Fixpoint hns_mul_stage_template (n : nat) : formula :=
  match n with
  | 0 => hns_mul_seed_template
  | S k => hns_mul_lift_template (hns_mul_stage_template k)
  end.

Definition hns_exp_lift_template (p : formula) : formula :=
  And (hns_nat (Var 0)) (And (hns_nat (Var 1))
    (Or (And (empty (Var 0)) (h_full_nat_one_formula (Var 1)))
      (Ex (Ex (And (successor (Var 1) (Var 2))
        (And (h_full_nat_add_formula (Var 0) (Var 0) (Var 3))
          (hns_rec_apply2 p (Var 1) (Var 0)))))))).
Fixpoint hns_exp_stage_template (n : nat) : formula :=
  match n with
  | 0 => hns_exp_interior_template
  | S k => hns_exp_lift_template (hns_exp_stage_template k)
  end.

Theorem hns_mul_exact_syntax : h_full_nat_mul_template = hns_mul_stage_template 5.
Proof. reflexivity. Qed.
Theorem hns_exp_exact_syntax : h_full_nat_exp_template = hns_exp_stage_template 5.
Proof. reflexivity. Qed.

Theorem hns_mul_seed_scoped : scoped 3 hns_mul_seed_template = true.
Proof. reflexivity. Qed.
Theorem hns_mul_lift_scoped p : scoped 3 p = true -> scoped 3 (hns_mul_lift_template p) = true.
Proof.
  intro Hp. change (scoped 9 (h_instance p [Var 6;Var 2;Var 0]) = true).
  apply h_instance_scoped; [exact Hp|repeat constructor].
Qed.
Theorem hns_mul_stage_scoped n : scoped 3 (hns_mul_stage_template n) = true.
Proof. induction n; [exact hns_mul_seed_scoped|now apply hns_mul_lift_scoped]. Qed.
Theorem hns_exp_seed_scoped : scoped 2 hns_exp_interior_template = true.
Proof. reflexivity. Qed.
Theorem hns_exp_lift_scoped p : scoped 2 p = true -> scoped 2 (hns_exp_lift_template p) = true.
Proof.
  intro Hp. change (scoped 8 (h_instance p [Var 2;Var 0]) = true).
  apply h_instance_scoped; [exact Hp|repeat constructor].
Qed.
Theorem hns_exp_stage_scoped n : scoped 2 (hns_exp_stage_template n) = true.
Proof. induction n; [exact hns_exp_seed_scoped|now apply hns_exp_lift_scoped]. Qed.

Print Assumptions hns_mul_exact_syntax.
Print Assumptions hns_exp_exact_syntax.

Theorem hns_template5_proper M (classic : h_classical) (HM : hs_model M)
    p h h' a a' b b' c c' d d' :
  hs_equality M h h' -> hs_equality M a a' -> hs_equality M b b' ->
  hs_equality M c c' -> hs_equality M d d' ->
  (hs_template_denote M [h;a;b;c;d] p <-> hs_template_denote M [h';a';b';c';d'] p).
Proof.
  intros Hh Ha Hb Hc Hd. unfold hs_template_denote.
  apply (hs_formula_denote_proper M classic HM).
  intros [|[|[|[|[|i]]]]]; cbn [hs_slots nth]; try assumption.
  apply hs_model_reflexive. exact HM.
Qed.

Theorem hns_eval4_fixed_denote M (classic : h_classical) (HM : hs_model M)
    rho p h a b c d : scoped 5 p = true ->
  (hs_formula_denote M rho (hns_eval4_fixed p h a b c d) <->
    hs_template_denote M [hs_term_denote M rho h; hs_term_denote M rho a;
      hs_term_denote M rho b; hs_term_denote M rho c; hs_term_denote M rho d] p).
Proof.
  intro Hp. unfold hns_eval4_fixed.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law|progress setoid_rewrite hss_denote_eq].
  setoid_rewrite (hs_instance_slots_denote M _ p
    [ren_term (fun x => 8 + x) h;Var 6;Var 4;Var 2;Var 0] Hp).
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend hs_term_denote map].
  repeat setoid_rewrite hs_term_denote_ren.
  cbn [hs_extend Nat.add].
  split.
  - intro H. exact (H _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)
      _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)
      _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)
      _ (hs_model_reflexive M HM _) _ (hs_model_reflexive M HM _)).
  - intros H za Eza xa Exa zb Ezb xb Exb zc Ezc xc Exc zd Ezd xd Exd.
    assert (Ea : hs_equality M (hs_term_denote M rho a) xa).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Exa Eza). }
    assert (Eb : hs_equality M (hs_term_denote M rho b) xb).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Exb Ezb). }
    assert (Ec : hs_equality M (hs_term_denote M rho c) xc).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Exc Ezc). }
    assert (Ed : hs_equality M (hs_term_denote M rho d) xd).
    { apply hs_model_symmetric; [exact HM|].
      exact (hs_model_transitive M HM _ _ _ Exd Ezd). }
    exact (proj1 (hns_template5_proper M classic HM p _ _ _ _ _ _ _ _ _ _
      (hs_model_reflexive M HM _) Ea Eb Ec Ed) H).
Qed.

Theorem hns_nat_denote M (classic : h_classical) rho a :
  hs_formula_denote M rho (hns_nat a) <-> hss_nat M (hs_term_denote M rho a).
Proof.
  unfold hns_nat. rewrite hss_instantiate1_denote, (hss_nat_template_denote M classic).
  cbn [slots1 hs_term_denote]. reflexivity.
Qed.

Definition hns_add_lift M (p : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop)
    a b c : Prop :=
  hss_nat M a /\ hss_nat M b /\ hss_nat M c /\
    ((hss_empty M b /\ hs_equality M c a) \/
      exists n q, hss_successor M n b /\ hss_successor M q c /\ p a n q).
Definition hns_mul_lift M (p : hs_carrier M -> hs_carrier M -> hs_carrier M -> Prop)
    a b c : Prop :=
  hss_nat M a /\ hss_nat M b /\ hss_nat M c /\
    ((hss_empty M c /\ (hss_empty M a \/ hss_empty M b)) \/
      (~ hss_empty M a /\ exists n q,
        hss_successor M n b /\ hfg_add M q a c /\ p a n q)).
Definition hns_exp_lift M (p : hs_carrier M -> hs_carrier M -> Prop) b c : Prop :=
  hss_nat M b /\ hss_nat M c /\
    ((hss_empty M b /\ hfg_one M c) \/
      exists n q, hss_successor M n b /\ hfg_add M q q c /\ p n q).

Lemma hns_and_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> ((P /\ Q) <-> (P' /\ Q')).
Proof. tauto. Qed.
Lemma hns_or_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> ((P \/ Q) <-> (P' \/ Q')).
Proof. tauto. Qed.
Lemma hns_ex_iff (X : Type) (P Q : X -> Prop) :
  (forall x, P x <-> Q x) -> ((exists x, P x) <-> (exists x, Q x)).
Proof. firstorder. Qed.

Local Opaque hns_nat hns_rec_apply2 hns_rec_apply3
  h_full_nat_add_formula h_full_nat_one_formula.

Theorem hns_add_lift_denote M (classic : h_classical) (HM : hs_model M) rho p :
  scoped 3 p = true ->
  (hs_formula_denote M rho (hns_add_lift_template p) <->
    hns_add_lift M (fun a b c => hs_template_denote M [a;b;c] p) (rho 0) (rho 1) (rho 2)).
Proof.
  intro Hp. unfold hns_add_lift_template, hns_add_lift.
  rewrite (hss_denote_and M classic), (hns_nat_denote M classic).
  rewrite (hss_denote_and M classic), (hns_nat_denote M classic).
  rewrite (hss_denote_and M classic), (hns_nat_denote M classic).
  repeat first [progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite (hss_denote_or M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)].
  repeat setoid_rewrite (hns_nat_denote M classic).
  setoid_rewrite (hns_rec_apply3_denote M classic HM _ p (Var 2) (Var 1) (Var 0) Hp).
  repeat setoid_rewrite (hss_successor_denote M classic).
  setoid_rewrite hss_empty_denote. setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hns_mul_lift_denote M (classic : h_classical) (HM : hs_model M) rho p :
  scoped 3 p = true ->
  (hs_formula_denote M rho (hns_mul_lift_template p) <->
    hns_mul_lift M (fun a b c => hs_template_denote M [a;b;c] p) (rho 0) (rho 1) (rho 2)).
Proof.
  intro Hp. unfold hns_mul_lift_template, hns_mul_lift.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_or M classic). apply hns_or_iff.
  - rewrite (hss_denote_and M classic). apply hns_and_iff.
    + apply hss_empty_denote.
    + rewrite (hss_denote_or M classic). apply hns_or_iff;
        apply hss_empty_denote.
  - rewrite (hss_denote_and M classic). apply hns_and_iff.
    + rewrite hss_denote_not, hss_empty_denote. reflexivity.
    + rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro n.
      rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro q.
      rewrite (hss_denote_and M classic). apply hns_and_iff.
      { apply hss_successor_denote. exact classic. }
      rewrite (hss_denote_and M classic). apply hns_and_iff.
      { apply hfg_add_formula_denote. }
      exact (hns_rec_apply3_denote M classic HM (hs_extend M q (hs_extend M n rho))
        p (Var 2) (Var 1) (Var 0) Hp).
Qed.

Theorem hns_exp_lift_denote M (classic : h_classical) (HM : hs_model M) rho p :
  scoped 2 p = true ->
  (hs_formula_denote M rho (hns_exp_lift_template p) <->
    hns_exp_lift M (fun a b => hs_template_denote M [a;b] p) (rho 0) (rho 1)).
Proof.
  intro Hp. unfold hns_exp_lift_template, hns_exp_lift.
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_and M classic). apply hns_and_iff.
  { apply hns_nat_denote. exact classic. }
  rewrite (hss_denote_or M classic). apply hns_or_iff.
  - rewrite (hss_denote_and M classic). apply hns_and_iff.
    + apply hss_empty_denote.
    + apply hfg_one_formula_denote.
  - rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro n.
    rewrite (hss_denote_ex M classic). apply hns_ex_iff. intro q.
    rewrite (hss_denote_and M classic). apply hns_and_iff.
    { apply hss_successor_denote. exact classic. }
    rewrite (hss_denote_and M classic). apply hns_and_iff.
    { apply hfg_add_formula_denote. }
    exact (hns_rec_apply2_denote M classic HM (hs_extend M q (hs_extend M n rho))
      p (Var 1) (Var 0) Hp).
Qed.

Theorem hns_full_add_naturals M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_add M a b c -> hss_nat M a /\ hss_nat M b /\ hss_nat M c.
Proof.
  unfold hfg_add, hs_template_denote. rewrite hns_add_exact_syntax.
  change (hs_formula_denote M (hs_slots M [a;b;c])
    (hns_add_lift_template (hns_add_stage_template 4)) ->
      hss_nat M a /\ hss_nat M b /\ hss_nat M c).
  rewrite (hns_add_lift_denote M classic HM _ _ (hns_add_stage_scoped 4)).
  unfold hns_add_lift. cbn [hs_slots nth]. tauto.
Qed.
Theorem hns_full_mul_naturals M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_mul M a b c -> hss_nat M a /\ hss_nat M b /\ hss_nat M c.
Proof.
  unfold hfg_mul, hs_template_denote. rewrite hns_mul_exact_syntax.
  change (hs_formula_denote M (hs_slots M [a;b;c])
    (hns_mul_lift_template (hns_mul_stage_template 4)) ->
      hss_nat M a /\ hss_nat M b /\ hss_nat M c).
  rewrite (hns_mul_lift_denote M classic HM _ _ (hns_mul_stage_scoped 4)).
  unfold hns_mul_lift. cbn [hs_slots nth]. tauto.
Qed.
Theorem hns_full_exp_naturals M (classic : h_classical) (HM : hs_model M) b c :
  hfg_exp M b c -> hss_nat M b /\ hss_nat M c.
Proof.
  unfold hfg_exp, hs_template_denote. rewrite hns_exp_exact_syntax.
  change (hs_formula_denote M (hs_slots M [b;c])
    (hns_exp_lift_template (hns_exp_stage_template 4)) -> hss_nat M b /\ hss_nat M c).
  rewrite (hns_exp_lift_denote M classic HM _ _ (hns_exp_stage_scoped 4)).
  unfold hns_exp_lift. cbn [hs_slots nth]. tauto.
Qed.

Print Assumptions hns_eval4_fixed_denote.
Print Assumptions hns_full_add_naturals.
Print Assumptions hns_full_mul_naturals.
Print Assumptions hns_full_exp_naturals.
