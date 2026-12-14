(** Value-level laws suffice for the ten original EA axioms. Each induction
    principle below is indexed by its actual source formula. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories EARelationalSemantics.
Unset Implicit Arguments.

Record er_base_laws (M : ea_rel_structure) : Prop := {
  erb_successor_nonzero : forall x sx z,
    er_successor M x sx -> er_zero M z -> ~ er_equality M sx z;
  erb_successor_injective : forall x y sx sy,
    er_successor M x sx -> er_successor M y sy -> er_equality M sx sy -> er_equality M x y;
  erb_add_zero : forall x z r,
    er_zero M z -> er_addition M x z r -> er_equality M r x;
  erb_add_successor : forall x y sy xy lhs rhs,
    er_successor M y sy -> er_addition M x y xy ->
    er_addition M x sy lhs -> er_successor M xy rhs -> er_equality M lhs rhs;
  erb_mul_zero : forall x z r,
    er_zero M z -> er_multiplication M x z r -> er_equality M r z;
  erb_mul_successor : forall x y sy xy lhs rhs,
    er_successor M y sy -> er_multiplication M x y xy ->
    er_multiplication M x sy lhs -> er_addition M xy x rhs -> er_equality M lhs rhs;
  erb_exp_zero : forall z one e,
    er_zero M z -> er_successor M z one -> er_exponent M z e -> er_equality M e one;
  erb_exp_successor : forall x sx ex esx sum,
    er_successor M x sx -> er_exponent M x ex -> er_exponent M sx esx ->
    er_addition M ex ex sum -> er_equality M esx sum;
  erb_order_zero : forall x z, er_zero M z ->
    (er_order M x z <-> er_equality M x z);
  erb_order_successor : forall x y sy, er_successor M y sy ->
    (er_order M x sy <-> er_order M x y \/ er_equality M x sy)
}.

Lemma er_var_eval M (A : er_algebra M) rho n : er_term_denote M rho (Var n) (rho n).
Proof. apply er_eq_refl, A. Qed.
Lemma er_fn1_eval M rho f a x y : er_term_denote M rho a x -> er_unary M f x y ->
  er_term_denote M rho (Fn1 f a) y.
Proof. intros H1 H2. exists x. auto. Qed.
Lemma er_fn2_eval M rho f a b x y z : er_term_denote M rho a x ->
  er_term_denote M rho b y -> er_binary M f x y z -> er_term_denote M rho (Fn2 f a b) z.
Proof. intros H1 H2 H3. exists x, y. auto. Qed.

Theorem er_base_laws_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (A : er_algebra M) (B : er_base_laws M) index p :
  ea_base_formula index (Var 0) (Var 1) = Some p ->
  forall rho, er_formula_denote M rho p.
Proof.
  destruct index as [|[|[|[|[|[|[|[|[|[|[|index]]]]]]]]]]]; cbn [ea_base_formula];
    intro H; try discriminate; inversion H; subst p; clear H; intro rho;
    pose proof (er_var_eval M A rho 0) as Hx;
    pose proof (er_var_eval M A rho 1) as Hy.
  - destruct (er_unary_total M A 0 (rho 0)) as [sx Hsx], (er_zero_total M A) as [z Hz].
    intro He. apply (erb_successor_nonzero M B _ _ _ Hsx Hz).
    apply (proj1 (er_eq_values M A rho (succ (Var 0)) zero sx z
      (er_fn1_eval M rho 0 (Var 0) _ _ Hx Hsx) Hz)), He.
  - destruct (er_unary_total M A 0 (rho 0)) as [sx Hsx].
    destruct (er_unary_total M A 0 (rho 1)) as [sy Hsy].
    intro He. apply (proj2 (er_eq_values M A rho (Var 0) (Var 1) _ _ Hx Hy)).
    eapply erb_successor_injective; [exact B|exact Hsx|exact Hsy|].
    apply (proj1 (er_eq_values M A rho (succ (Var 0)) (succ (Var 1)) sx sy
      (er_fn1_eval M rho 0 (Var 0) _ _ Hx Hsx)
      (er_fn1_eval M rho 0 (Var 1) _ _ Hy Hsy))), He.
  - destruct (er_zero_total M A) as [z Hz].
    destruct (er_binary_total M A 0 (rho 0) z) as [r Hr].
    apply (proj2 (er_eq_values M A rho _ (Var 0) r (rho 0)
      (er_fn2_eval M rho 0 (Var 0) zero _ _ _ Hx Hz Hr) Hx)).
    exact (erb_add_zero M B _ _ _ Hz Hr).
  - destruct (er_unary_total M A 0 (rho 1)) as [sy Hsy].
    destruct (er_binary_total M A 0 (rho 0) (rho 1)) as [xy Hxy].
    destruct (er_binary_total M A 0 (rho 0) sy) as [lhs Hl].
    destruct (er_unary_total M A 0 xy) as [rhs Hr].
    apply (proj2 (er_eq_values M A rho _ _ lhs rhs
      (er_fn2_eval M rho 0 (Var 0) (succ (Var 1)) _ _ _ Hx
        (er_fn1_eval M rho 0 (Var 1) _ _ Hy Hsy) Hl)
      (er_fn1_eval M rho 0 (add (Var 0) (Var 1)) _ _
        (er_fn2_eval M rho 0 (Var 0) (Var 1) _ _ _ Hx Hy Hxy) Hr))).
    exact (erb_add_successor M B _ _ _ _ _ _ Hsy Hxy Hl Hr).
  - destruct (er_zero_total M A) as [z Hz].
    destruct (er_binary_total M A 1 (rho 0) z) as [r Hr].
    apply (proj2 (er_eq_values M A rho _ zero r z
      (er_fn2_eval M rho 1 (Var 0) zero _ _ _ Hx Hz Hr) Hz)).
    exact (erb_mul_zero M B _ _ _ Hz Hr).
  - destruct (er_unary_total M A 0 (rho 1)) as [sy Hsy].
    destruct (er_binary_total M A 1 (rho 0) (rho 1)) as [xy Hxy].
    destruct (er_binary_total M A 1 (rho 0) sy) as [lhs Hl].
    destruct (er_binary_total M A 0 xy (rho 0)) as [rhs Hr].
    apply (proj2 (er_eq_values M A rho _ _ lhs rhs
      (er_fn2_eval M rho 1 (Var 0) (succ (Var 1)) _ _ _ Hx
        (er_fn1_eval M rho 0 (Var 1) _ _ Hy Hsy) Hl)
      (er_fn2_eval M rho 0 (mul (Var 0) (Var 1)) (Var 0) _ _ _
        (er_fn2_eval M rho 1 (Var 0) (Var 1) _ _ _ Hx Hy Hxy) Hx Hr))).
    exact (erb_mul_successor M B _ _ _ _ _ _ Hsy Hxy Hl Hr).
  - destruct (er_zero_total M A) as [z Hz].
    destruct (er_unary_total M A 0 z) as [one Hone].
    destruct (er_unary_total M A 1 z) as [e He].
    apply (proj2 (er_eq_values M A rho _ _ e one
      (er_fn1_eval M rho 1 zero _ _ Hz He) (er_fn1_eval M rho 0 zero _ _ Hz Hone))).
    exact (erb_exp_zero M B _ _ _ Hz Hone He).
  - destruct (er_unary_total M A 0 (rho 0)) as [sx Hsx].
    destruct (er_unary_total M A 1 (rho 0)) as [ex Hex].
    destruct (er_unary_total M A 1 sx) as [esx Hesx].
    destruct (er_binary_total M A 0 ex ex) as [sum Hsum].
    pose proof (er_fn1_eval M rho 1 (Var 0) _ _ Hx Hex) as Hexp.
    apply (proj2 (er_eq_values M A rho _ _ esx sum
      (er_fn1_eval M rho 1 (succ (Var 0)) _ _
        (er_fn1_eval M rho 0 (Var 0) _ _ Hx Hsx) Hesx)
      (er_fn2_eval M rho 0 (exp2 (Var 0)) (exp2 (Var 0)) _ _ _ Hexp Hexp Hsum))).
    exact (erb_exp_successor M B _ _ _ _ _ Hsx Hex Hesx Hsum).
  - destruct (er_zero_total M A) as [z Hz].
    apply (proj2 (er_iff_denote M classical rho _ _)).
    rewrite (er_le_values M A rho (Var 0) zero _ _ Hx Hz),
      (er_eq_values M A rho (Var 0) zero _ _ Hx Hz).
    exact (erb_order_zero M B _ _ Hz).
  - destruct (er_unary_total M A 0 (rho 1)) as [sy Hsy].
    pose proof (er_fn1_eval M rho 0 (Var 1) _ _ Hy Hsy) as Hsucc.
    apply (proj2 (er_iff_denote M classical rho _ _)).
    rewrite (er_or_denote M classical rho _ _),
      (er_le_values M A rho (Var 0) (succ (Var 1)) _ _ Hx Hsucc),
      (er_le_values M A rho (Var 0) (Var 1) _ _ Hx Hy),
      (er_eq_values M A rho (Var 0) (succ (Var 1)) _ _ Hx Hsucc).
    exact (erb_order_successor M B _ _ _ Hsy).
Qed.

Lemma er_subst0_value M (A : er_algebra M) rho p t x :
  er_term_denote M rho t x ->
  (er_formula_denote M rho (subst0 t p) <-> er_formula_denote M (er_extend M x rho) p).
Proof.
  intro Hx. unfold subst0. apply (er_formula_denote_subst M A).
  intros [|n]; cbn [single er_extend er_term_denote]; [exact Hx|apply er_eq_refl, A].
Qed.

Lemma er_succ_subst_value M (A : er_algebra M) rho p x y :
  er_successor M x y ->
  (er_formula_denote M (er_extend M x rho) (subst succ_subst p) <->
   er_formula_denote M (er_extend M y rho) p).
Proof.
  intro Hxy. apply (er_formula_denote_subst M A).
  intros [|n]; cbn [succ_subst er_extend er_term_denote succ].
  - exists x. split; [apply er_eq_refl, A|exact Hxy].
  - apply er_eq_refl, A.
Qed.

Definition er_formula_induction M p : Prop := forall rho,
  (forall z, er_zero M z -> er_formula_denote M (er_extend M z rho) p) ->
  (forall x y, er_successor M x y -> er_formula_denote M (er_extend M x rho) p ->
    er_formula_denote M (er_extend M y rho) p) ->
  forall x, er_formula_denote M (er_extend M x rho) p.

Theorem er_induction_values_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (A : er_algebra M) p : er_formula_induction M p ->
    forall rho, er_formula_denote M rho (induction_formula p).
Proof.
  intros HI rho. unfold induction_formula. cbn [er_formula_denote]. intro Hante.
  apply (er_and_denote M classical rho _ _) in Hante as [Hzero Hstep].
  apply (HI rho).
  - intros z Hz. apply (proj1 (er_subst0_value M A rho p zero z Hz)), Hzero.
  - intros x y Hxy Hx. apply (proj1 (er_succ_subst_value M A rho p x y Hxy)).
    exact (Hstep x Hx).
Qed.

Theorem er_model_from_value_laws M (classical : forall P : Prop, ~ ~ P -> P)
    (A : er_algebra M) (B : er_base_laws M)
    (HI : forall p, delta0b TEA p = true -> er_formula_induction M p) : er_model M.
Proof.
  constructor; [exact A| |].
  - exact (er_base_laws_sound M classical A B).
  - intros p Hp. apply er_induction_values_sound; [exact classical|exact A|]. now apply HI.
Qed.

Print Assumptions er_base_laws_sound.
Print Assumptions er_subst0_value.
Print Assumptions er_succ_subst_value.
Print Assumptions er_induction_values_sound.
Print Assumptions er_model_from_value_laws.
