(** The cap guard bounds every source computation and every computation
    inside the guard itself, including its partial sums. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra SumRelationalSemantics
  EAPredicateBoundedTerms EAPredicateBoundedTermSemantics EAPredicateBoundedSyntax.
Unset Implicit Arguments.

Fixpoint epb_formula_ready M rho p C : Prop :=
  match p with
  | Eq a b | Rel2 _ a b =>
      (forall v, er_term_denote M rho a v -> epb_term_eval M rho a C v) /\
      (forall v, er_term_denote M rho b v -> epb_term_eval M rho b C v)
  | Imp p q => epb_formula_ready M rho p C /\ epb_formula_ready M rho q C
  | Not p => epb_formula_ready M rho p C
  | _ => True
  end.

Section FormulaBounds.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma epb_term_bound_ready t rho C : er_term_denote M rho (epb_term_bound t) C ->
  (forall v, er_term_denote M rho t v -> epb_term_eval M rho t C v) /\
  epb_term_eval M rho (epb_term_bound t) C C.
Proof.
  intro HC. split.
  - intros v Hv. exact (proj1 (epb_term_bound_complete M classic HM t rho v C Hv HC)).
  - destruct (er_term_total M A rho t) as [v Hv].
    exact (proj2 (epb_term_bound_complete M classic HM t rho v C Hv HC)).
Qed.

Lemma epb_pair_bound_ready a b rho C :
  er_term_denote M rho (add (epb_term_bound a) (epb_term_bound b)) C ->
  ((forall v, er_term_denote M rho a v -> epb_term_eval M rho a C v) /\
   (forall v, er_term_denote M rho b v -> epb_term_eval M rho b C v)) /\
  epb_term_eval M rho (add (epb_term_bound a) (epb_term_bound b)) C C.
Proof.
  intros [x [y [Hx [Hy HC]]]].
  destruct (epb_term_bound_ready a rho x Hx) as [Ha Hxx],
    (epb_term_bound_ready b rho y Hy) as [Hb Hyy].
  pose proof (ean_add_lower_left M classic HM x y C HC) as HxC.
  pose proof (ean_add_lower_right M classic HM x y C HC) as HyC. split.
  - split; intros v Hv.
    + exact (epb_term_eval_monotone M classic HM a rho x C v HxC (Ha v Hv)).
    + exact (epb_term_eval_monotone M classic HM b rho y C v HyC (Hb v Hv)).
  - split; [apply ean_order_reflexive; assumption|]. exists x,y.
    split; [exact (epb_term_eval_monotone M classic HM _ rho x C x HxC Hxx)|].
    split; [exact (epb_term_eval_monotone M classic HM _ rho y C y HyC Hyy)|exact HC].
Qed.

Theorem epb_formula_ready_monotone p rho C D : er_order M C D ->
  epb_formula_ready M rho p C -> epb_formula_ready M rho p D.
Proof.
  induction p; cbn [epb_formula_ready]; intros HCD H; try exact I.
  - destruct H as [Ha Hb]. split; intros v Hv.
    + exact (epb_term_eval_monotone M classic HM t rho C D v HCD (Ha v Hv)).
    + exact (epb_term_eval_monotone M classic HM t0 rho C D v HCD (Hb v Hv)).
  - destruct H as [Ha Hb]. split; intros v Hv.
    + exact (epb_term_eval_monotone M classic HM t rho C D v HCD (Ha v Hv)).
    + exact (epb_term_eval_monotone M classic HM t0 rho C D v HCD (Hb v Hv)).
  - destruct H as [Hp Hq]. split; [now apply IHp1|now apply IHp2].
  - now apply IHp.
Qed.

Theorem epb_formula_bound_ready p rho C : er_term_denote M rho (epb_formula_bound p) C ->
  epb_formula_ready M rho p C /\ epb_term_eval M rho (epb_formula_bound p) C C.
Proof.
  revert rho C. induction p; intros rho C HC; cbn [epb_formula_bound epb_formula_ready] in *.
  - exact (epb_pair_bound_ready t t0 rho C HC).
  - split; [exact I|]. split; [apply ean_order_reflexive; assumption|exact HC].
  - exact (epb_pair_bound_ready t t0 rho C HC).
  - split; [exact I|]. split; [apply ean_order_reflexive; assumption|exact HC].
  - destruct HC as [x [y [Hx [Hy HC]]]].
    destruct (IHp1 rho x Hx) as [Hp Hxx], (IHp2 rho y Hy) as [Hq Hyy].
    pose proof (ean_add_lower_left M classic HM x y C HC) as HxC.
    pose proof (ean_add_lower_right M classic HM x y C HC) as HyC. split.
    + split.
      * exact (epb_formula_ready_monotone p1 rho x C HxC Hp).
      * exact (epb_formula_ready_monotone p2 rho y C HyC Hq).
    + split; [apply ean_order_reflexive; assumption|]. exists x,y.
      split; [exact (epb_term_eval_monotone M classic HM _ rho x C x HxC Hxx)|].
      split; [exact (epb_term_eval_monotone M classic HM _ rho y C y HyC Hyy)|exact HC].
  - exact (IHp rho C HC).
  - split; [exact I|]. split; [apply ean_order_reflexive; assumption|exact HC].
Qed.

End FormulaBounds.

Print Assumptions epb_formula_ready_monotone.
Print Assumptions epb_formula_bound_ready.
