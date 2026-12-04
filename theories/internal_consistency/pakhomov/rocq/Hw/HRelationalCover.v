(** A functional setoid cover of a relational H model, without choice.
    Objects are finite V-bar terms over constants from the original carrier.
    Evaluation is total and unique modulo equality.  Only finitely many
    values are selected when transporting an individual formula. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws HRelationalSemantics HSetoidSemantics.
Unset Implicit Arguments.

Inductive hrc_object (M : ea_rel_structure) : Type :=
| hrc_const : er_carrier M -> hrc_object M
| hrc_vbar : hrc_object M -> hrc_object M.
Arguments hrc_const M _ : clear implicits.
Arguments hrc_vbar M _ : clear implicits.

Fixpoint hrc_value M (o : hrc_object M) (a : er_carrier M) : Prop :=
  match o with
  | hrc_const _ x => er_equality M x a
  | hrc_vbar _ u => exists x, hrc_value M u x /\ er_successor M x a
  end.

Definition hrc_structure M : h_setoid_structure :=
  {| hs_carrier := hrc_object M;
     hs_equality := fun a b => exists x y,
       hrc_value M a x /\ hrc_value M b y /\ er_equality M x y;
     hs_membership := fun a b => exists x y,
       hrc_value M a x /\ hrc_value M b y /\ er_order M x y;
     hs_hierarchy := hrc_vbar M;
     hs_default := hrc_const M (er_default M) |}.

Section CoverValues.
Context (M : ea_rel_structure) (A : er_algebra M).

Theorem hrc_value_total o : exists a, hrc_value M o a.
Proof.
  induction o as [x|o [x Hx]].
  - exists x. apply er_eq_refl, A.
  - destruct (er_unary_total M A 0 x) as [y Hy]. exists y,x. auto.
Qed.

Theorem hrc_value_proper o a b : er_equality M a b ->
  (hrc_value M o a <-> hrc_value M o b).
Proof.
  intro E. destruct o as [x|o]; cbn [hrc_value].
  - split; intro H.
    + exact (er_eq_trans M A x a b H E).
    + exact (er_eq_trans M A x b a H (er_eq_sym M A a b E)).
  - split; intros [x [Hx H]]; exists x; split; [exact Hx| |exact Hx|].
    + exact (proj1 (er_unary_proper M A 0 x x a b (er_eq_refl M A x) E) H).
    + exact (proj2 (er_unary_proper M A 0 x x a b (er_eq_refl M A x) E) H).
Qed.

Theorem hrc_value_unique o a b : hrc_value M o a -> hrc_value M o b -> er_equality M a b.
Proof.
  revert a b. induction o as [x|o IH]; intros a b; cbn [hrc_value].
  - intros Ha Hb. exact (er_eq_trans M A a x b (er_eq_sym M A x a Ha) Hb).
  - intros [x [Hx Ha]] [y [Hy Hb]]. apply (er_unary_unique M A 0 x a b Ha).
    exact (proj2 (er_unary_proper M A 0 x y b b (IH x y Hx Hy) (er_eq_refl M A b)) Hb).
Qed.

Theorem hrc_value_at o a : hrc_value M o a -> forall b,
  (hrc_value M o b <-> er_equality M a b).
Proof.
  intros Ha b. split; [apply hrc_value_unique; exact Ha|].
  intro E. exact (proj1 (hrc_value_proper o a b E) Ha).
Qed.

Theorem hrc_finite_valuation n tau : exists rho : er_valuation M,
  forall i, i < n -> hrc_value M (tau i) (rho i).
Proof.
  induction n as [|n [rho Hrho]].
  - exists (fun _ => er_default M). intros i Hi. lia.
  - destruct (hrc_value_total (tau n)) as [x Hx].
    exists (fun i => if Nat.eqb i n then x else rho i).
    intros i Hi. destruct (Nat.eqb_spec i n) as [->|Hne]; [exact Hx|].
    apply Hrho. lia.
Qed.

End CoverValues.

Fixpoint hrc_term_scope (t : term) : nat :=
  match t with
  | Var i => S i
  | Fn0 _ => 0
  | Fn1 _ a => hrc_term_scope a
  | Fn2 _ a b => Nat.max (hrc_term_scope a) (hrc_term_scope b)
  end.
Fixpoint hrc_scope (p : formula) : nat :=
  match p with
  | Eq a b | Rel2 _ a b => Nat.max (hrc_term_scope a) (hrc_term_scope b)
  | Rel1 _ a => hrc_term_scope a
  | Rel3 _ a b c => Nat.max (Nat.max (hrc_term_scope a) (hrc_term_scope b)) (hrc_term_scope c)
  | Imp p q => Nat.max (hrc_scope p) (hrc_scope q)
  | Not p | All p => hrc_scope p
  end.

Lemma hrc_term_scoped t n : hrc_term_scope t <= n -> scoped_term n t = true.
Proof.
  revert n. induction t; intros bound H; cbn [hrc_term_scope] in H;
    cbn [scoped_term]; try reflexivity.
  - apply Nat.ltb_lt. lia.
  - apply IHt, H.
  - apply andb_true_iff. split; [apply IHt1|apply IHt2]; lia.
Qed.

Theorem hrc_scoped p n : hrc_scope p <= n -> scoped n p = true.
Proof.
  revert n. induction p; intros bound H; cbn [hrc_scope] in H; cbn [scoped];
    repeat rewrite andb_true_iff; try (repeat split; apply hrc_term_scoped; lia).
  - split; [apply IHp1|apply IHp2]; lia.
  - apply IHp, H.
  - apply IHp. lia.
Qed.

Section CoverDenotation.
Context (M : ea_rel_structure) (A : er_algebra M).

Theorem hrc_term_denote t : term_wf TH t = true -> forall n tau rho,
  scoped_term n t = true ->
  (forall i, i < n -> hrc_value M (tau i) (rho i)) -> forall a,
  (hrc_value M (hs_term_denote (hrc_structure M) tau t) a <-> er_term_denote M rho t a).
Proof.
  induction t as [i|f|f t IH|f t IH u IHu]; intros Hw n tau rho Hs Hrho a;
    cbn [term_wf fn0_ok fn1_ok fn2_ok] in Hw; try discriminate.
  - cbn [hs_term_denote er_term_denote]. apply hrc_value_at; [exact A|].
    apply Hrho. now apply Nat.ltb_lt in Hs.
  - destruct f as [|f]; cbn in Hw; [|discriminate].
    cbn [hs_term_denote hs_hierarchy hrc_structure hrc_value er_term_denote er_unary].
    setoid_rewrite (IH Hw n tau rho Hs Hrho). reflexivity.
Qed.

Theorem hrc_formula_denote p : formula_wf TH p = true -> forall n tau rho,
  scoped n p = true -> (forall i, i < n -> hrc_value M (tau i) (rho i)) ->
  (hs_formula_denote (hrc_structure M) tau p <-> er_formula_denote M rho p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros Hw n tau rho Hs Hrho; cbn [formula_wf rel1_ok rel2_ok rel3_ok] in Hw;
    try discriminate.
  - apply andb_true_iff in Hw as [Ht Hu]. apply andb_true_iff in Hs as [Hst Hsu].
    cbn [hs_formula_denote hs_equality hrc_structure er_formula_denote].
    setoid_rewrite (hrc_term_denote t Ht n tau rho Hst Hrho).
    setoid_rewrite (hrc_term_denote u Hu n tau rho Hsu Hrho). reflexivity.
  - destruct r as [|r]; cbn in Hw; [|discriminate].
    apply andb_true_iff in Hw as [Ht Hu]. apply andb_true_iff in Hs as [Hst Hsu].
    cbn [hs_formula_denote hs_membership hrc_structure er_formula_denote Nat.eqb].
    setoid_rewrite (hrc_term_denote t Ht n tau rho Hst Hrho).
    setoid_rewrite (hrc_term_denote u Hu n tau rho Hsu Hrho). reflexivity.
  - apply andb_true_iff in Hw as [Hp Hq]. apply andb_true_iff in Hs as [Hsp Hsq].
    cbn [hs_formula_denote er_formula_denote].
    now rewrite (IHp Hp n tau rho Hsp Hrho), (IHq Hq n tau rho Hsq Hrho).
  - cbn [hs_formula_denote er_formula_denote]. now rewrite (IHp Hw n tau rho Hs Hrho).
  - change ((forall o, hs_formula_denote (hrc_structure M) (hs_extend (hrc_structure M) o tau) p)
      <-> forall x, er_formula_denote M (er_extend M x rho) p).
    split.
    + intros H x. apply (proj1 (IHp Hw (S n)
        (hs_extend (hrc_structure M) (hrc_const M x) tau) (er_extend M x rho) Hs
        ltac:(intros [|i] Hi; cbn [hs_extend er_extend hrc_value];
          [apply er_eq_refl, A|apply Hrho; lia]))), H.
    + intros H o. destruct (hrc_value_total M A o) as [x Hx].
      apply (proj2 (IHp Hw (S n) (hs_extend (hrc_structure M) o tau)
        (er_extend M x rho) Hs
        ltac:(intros [|i] Hi; cbn [hs_extend er_extend]; [exact Hx|apply Hrho; lia]))), H.
Qed.

Theorem hrc_embed_denote p rho : formula_wf TH p = true ->
  (hs_formula_denote (hrc_structure M) (fun i => hrc_const M (rho i)) p <->
    er_formula_denote M rho p).
Proof.
  intro Hp. apply (hrc_formula_denote p Hp (hrc_scope p));
    [apply hrc_scoped; lia|intros i _; apply er_eq_refl, A].
Qed.

End CoverDenotation.

Theorem hrc_model M (classic : forall P : Prop, ~~P -> P) (HM : hr_model M) :
  hs_model (hrc_structure M).
Proof.
  intros tag p Hp tau. pose (A := hr_algebra M HM).
  destruct (hrc_finite_valuation M A (hrc_scope p) tau) as [rho Hrho].
  apply (proj2 (hrc_formula_denote M A p (@accepted_axiom_language TH tag p Hp)
    (hrc_scope p) tau rho (hrc_scoped p (hrc_scope p) ltac:(lia)) Hrho)).
  exact (hr_axiom_sound M classic HM tag p Hp rho).
Qed.

Print Assumptions hrc_value_total.
Print Assumptions hrc_finite_valuation.
Print Assumptions hrc_formula_denote.
Print Assumptions hrc_embed_denote.
Print Assumptions hrc_model.
