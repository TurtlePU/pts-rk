(** Functional models of the exact EA FOL signature induce the relational
    setoid models used by the native arithmetic library.  Equality remains a
    predicate; all congruence laws come from the original logical axioms. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws ArithmeticGraphs EAFOLBridgeSyntax.
From FOL.Completeness Require Import TarskiCompleteness.
Unset Implicit Arguments.
#[local] Existing Instance ea_fol_functions.
#[local] Existing Instance ea_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Section FunctionalModel.
Context {D : Type} (I : @FragmentCore.interp ea_fol_functions ea_fol_predicates D).
Definition eaf_eq x y := @FragmentCore.i_atom _ _ D I true (ea_vec2 x y).
Definition eaf_le x y := @FragmentCore.i_atom _ _ D I false (ea_vec2 x y).
Definition eaf_zero := @FragmentCore.i_func _ _ D I EAFZero (Vector.nil D).
Definition eaf_succ x := @FragmentCore.i_func _ _ D I EAFSucc (ea_vec1 x).
Definition eaf_exp x := @FragmentCore.i_func _ _ D I EAFExp (ea_vec1 x).
Definition eaf_add x y := @FragmentCore.i_func _ _ D I EAFAdd (ea_vec2 x y).
Definition eaf_mul x y := @FragmentCore.i_func _ _ D I EAFMul (ea_vec2 x y).
Definition eaf_unary f x := match f with 0 => eaf_succ x | _ => eaf_exp x end.
Definition eaf_binary f x y := match f with 0 => eaf_add x y | _ => eaf_mul x y end.

Definition er_of_eafol (d : D) : ea_rel_structure :=
  {| er_carrier := D; er_equality := eaf_eq;
     er_zero := fun x => eaf_eq eaf_zero x;
     er_successor := fun x y => eaf_eq (eaf_succ x) y;
     er_exponent := fun x y => eaf_eq (eaf_exp x) y;
     er_addition := fun x y z => eaf_eq (eaf_add x y) z;
     er_multiplication := fun x y z => eaf_eq (eaf_mul x y) z;
     er_order := eaf_le; er_default := d |}.

Definition eaf_axioms := forall tag p,
  axiom_formula TEA tag = Some p -> forall rho,
  @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on rho
    (ea_encode p).

Context (classic : forall P : Prop, ~~ P -> P) (HT : eaf_axioms).

Lemma eaf_refl x : eaf_eq x x.
Proof. exact (HT (LEqRefl (Var 0)) _ eq_refl (fun _ => x)). Qed.
Lemma eaf_euclid x y z : eaf_eq x y -> eaf_eq x z -> eaf_eq y z.
Proof.
  exact (HT (LEqEuclid (Var 0) (Var 1) (Var 2)) _ eq_refl
    (fun n => match n with 0 => x | 1 => y | _ => z end)).
Qed.
Lemma eaf_sym x y : eaf_eq x y -> eaf_eq y x.
Proof. intro H. exact (eaf_euclid x y x H (eaf_refl x)). Qed.
Lemma eaf_trans x y z : eaf_eq x y -> eaf_eq y z -> eaf_eq x z.
Proof. intros H K. exact (eaf_euclid y x z (eaf_sym x y H) K). Qed.
Lemma eaf_eq_proper x x' y y' : eaf_eq x x' -> eaf_eq y y' ->
  (eaf_eq x y <-> eaf_eq x' y').
Proof.
  intros Hx Hy. split; intro H.
  - eapply eaf_trans; [exact (eaf_sym x x' Hx)|]. eapply eaf_trans; eassumption.
  - eapply eaf_trans; [exact Hx|]. eapply eaf_trans; [exact H|now apply eaf_sym].
Qed.
Lemma eaf_unary_congr f x y : eaf_eq x y -> eaf_eq (eaf_unary f x) (eaf_unary f y).
Proof.
  destruct f as [|f].
  - exact (HT (LFn1 0 (Var 0) (Var 1)) _ eq_refl
      (fun n => match n with 0 => x | _ => y end)).
  - exact (HT (LFn1 1 (Var 0) (Var 1)) _ eq_refl
      (fun n => match n with 0 => x | _ => y end)).
Qed.
Lemma eaf_binary_congr f x x' y y' : eaf_eq x x' -> eaf_eq y y' ->
  eaf_eq (eaf_binary f x y) (eaf_binary f x' y').
Proof.
  destruct f as [|f].
  - exact (HT (LFn2 0 (Var 0) (Var 1) (Var 2) (Var 3)) _ eq_refl
      (fun n => match n with 0 => x | 1 => x' | 2 => y | _ => y' end)).
  - exact (HT (LFn2 1 (Var 0) (Var 1) (Var 2) (Var 3)) _ eq_refl
      (fun n => match n with 0 => x | 1 => x' | 2 => y | _ => y' end)).
Qed.
Lemma eaf_order_proper x x' y y' : eaf_eq x x' -> eaf_eq y y' ->
  (eaf_le x y <-> eaf_le x' y').
Proof.
  intros Hx Hy.
  pose proof (HT (LRel2 0 (Var 0) (Var 1) (Var 2) (Var 3)) _ eq_refl
    (fun n => match n with 0 => x | 1 => x' | 2 => y | _ => y' end)) as H.
  change (eaf_eq x x' -> eaf_eq y y' ->
    ~ ((eaf_le x y -> eaf_le x' y') -> ~ (eaf_le x' y' -> eaf_le x y))) in H.
  specialize (H Hx Hy). split; intro Hp; apply classic; tauto.
Qed.

Theorem eaf_algebra d : er_algebra (er_of_eafol d).
Proof.
  constructor; cbn [er_of_eafol er_equality er_zero er_order].
  - apply eaf_refl.
  - apply eaf_sym.
  - apply eaf_trans.
  - exists eaf_zero. apply eaf_refl.
  - intros x y. apply eaf_euclid.
  - intros x y E. apply eaf_eq_proper; [apply eaf_refl|exact E].
  - intros f x. exists (eaf_unary f x). destruct f;
      cbn [er_unary er_of_eafol er_successor er_exponent eaf_unary]; apply eaf_refl.
  - intros [|f] x y z; cbn [er_unary er_of_eafol er_successor er_exponent]; apply eaf_euclid.
  - intros f x x' y y' Hx Hy.
    pose proof (eaf_eq_proper (eaf_unary f x) (eaf_unary f x') y y'
      (eaf_unary_congr f x x' Hx) Hy) as H. destruct f; exact H.
  - intros f x y. exists (eaf_binary f x y). destruct f;
      cbn [er_binary er_of_eafol er_addition er_multiplication eaf_binary]; apply eaf_refl.
  - intros [|f] x y z w; cbn [er_binary er_of_eafol er_addition er_multiplication]; apply eaf_euclid.
  - intros f x x' y y' z z' Hx Hy Hz.
    pose proof (eaf_eq_proper (eaf_binary f x y) (eaf_binary f x' y') z z'
      (eaf_binary_congr f x x' y y' Hx Hy) Hz) as H. destruct f; exact H.
  - apply eaf_order_proper.
Qed.

Lemma eaf_unary_graph d f x y : er_unary (er_of_eafol d) f x y =
  eaf_eq (eaf_unary f x) y.
Proof. destruct f; reflexivity. Qed.
Lemma eaf_binary_graph d f x y z : er_binary (er_of_eafol d) f x y z =
  eaf_eq (eaf_binary f x y) z.
Proof. destruct f; reflexivity. Qed.

Definition eaf_eval rho t :=
  @FragmentCore.eval ea_fol_functions ea_fol_predicates D I rho (ea_encode_term t).

Theorem eaf_term_denote d rho t v :
  er_term_denote (er_of_eafol d) rho t v <-> eaf_eq (eaf_eval rho t) v.
Proof.
  revert v. induction t as [n|f|f t IH|f t IH u JH]; intro v.
  - reflexivity.
  - reflexivity.
  - cbn [er_term_denote]. setoid_rewrite eaf_unary_graph.
    assert (E : eaf_eval rho (Fn1 f t) = eaf_unary f (eaf_eval rho t))
      by (destruct f; reflexivity).
    rewrite E. split.
    + intros [x [Hx H]]. exact (eaf_trans _ _ _ (eaf_unary_congr f _ x (proj1 (IH x) Hx)) H).
    + intro H. exists (eaf_eval rho t). split; [apply IH, eaf_refl|exact H].
  - cbn [er_term_denote]. setoid_rewrite eaf_binary_graph.
    assert (E : eaf_eval rho (Fn2 f t u) = eaf_binary f (eaf_eval rho t) (eaf_eval rho u))
      by (destruct f; reflexivity).
    rewrite E. split.
    + intros [x [y [Hx [Hy H]]]]. exact (eaf_trans _ _ _
        (eaf_binary_congr f _ x _ y (proj1 (IH x) Hx) (proj1 (JH y) Hy)) H).
    + intro H. exists (eaf_eval rho t), (eaf_eval rho u).
      split; [apply IH, eaf_refl|]. split; [apply JH, eaf_refl|exact H].
Qed.

Theorem eaf_encode_denote d rho p : formula_wf TEA p = true ->
  (@FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on rho
      (ea_encode p) <-> er_formula_denote (er_of_eafol d) rho p).
Proof.
  revert rho. induction p as [t u|r t|r t u|r t u v|p IH q JH|p IH|p IH];
    intros rho Hw; cbn in Hw; try discriminate.
  - change (eaf_eq (eaf_eval rho t) (eaf_eval rho u) <->
      er_formula_denote (er_of_eafol d) rho (Eq t u)).
    symmetry. apply (er_eq_values (er_of_eafol d) (eaf_algebra d) rho t u
      (eaf_eval rho t) (eaf_eval rho u)); apply eaf_term_denote, eaf_refl.
  - destruct r; cbn in Hw; try discriminate.
    change (eaf_le (eaf_eval rho t) (eaf_eval rho u) <->
      er_formula_denote (er_of_eafol d) rho (le t u)).
    symmetry. apply (er_le_values (er_of_eafol d) (eaf_algebra d) rho t u
      (eaf_eval rho t) (eaf_eval rho u)); apply eaf_term_denote, eaf_refl.
  - apply andb_true_iff in Hw as [Hp Hq]. cbn. now rewrite IH, JH.
  - cbn. now rewrite IH.
  - cbn. split; intros H x; apply IH; [exact Hw|apply H|exact Hw|apply H].
Qed.

Lemma eaf_base_language n p : ea_base_formula n (Var 0) (Var 1) = Some p ->
  formula_wf TEA p = true.
Proof.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]; cbn [ea_base_formula];
    intro H; try discriminate; inversion H; reflexivity.
Qed.

Theorem eaf_model d : er_model (er_of_eafol d).
Proof.
  constructor; [apply eaf_algebra| |].
  - intros n p H rho. apply (proj1 (eaf_encode_denote d rho p
      (eaf_base_language n p H))).
    apply HT with (tag := EABase n (Var 0) (Var 1)).
    unfold axiom_formula, raw_axiom. cbn [is_ea]. rewrite H.
    unfold guard. now rewrite (eaf_base_language n p H).
  - intros p Hp rho. pose proof (delta0_induction_recognized p Hp) as H.
    apply (proj1 (eaf_encode_denote d rho (induction_formula p)
      (@accepted_axiom_language TEA (EAInd p) _ H))).
    now apply HT with (tag := EAInd p).
Qed.

End FunctionalModel.
Print Assumptions eaf_algebra.
Print Assumptions eaf_term_denote.
Print Assumptions eaf_encode_denote.
Print Assumptions eaf_model.
