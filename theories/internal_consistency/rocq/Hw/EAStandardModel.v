(** Standard arithmetic soundness, used only for the finite-domain branch of
    margin removal. The nonstandard conservation proof uses a separate model. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories ArithmeticSemantics
  EARelationalSemantics EARelationalModelLaws EAInterpretation.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eas_structure : ea_rel_structure :=
  {| er_carrier := N;
     er_equality := @eq N;
     er_zero := fun x => x = 0;
     er_successor := fun x y => N.succ x = y;
     er_exponent := fun x y => 2 ^ x = y;
     er_addition := fun x y z => x + y = z;
     er_multiplication := fun x y z => x * y = z;
     er_order := N.le;
     er_default := 0 |}.

Theorem eas_algebra : er_algebra eas_structure.
Proof.
  constructor; cbn [eas_structure er_equality er_zero er_order].
  - reflexivity.
  - intros; now symmetry.
  - intros; now transitivity y.
  - now exists 0.
  - intros; congruence.
  - intros x y ->. reflexivity.
  - intros [|f] x; cbn [er_unary eas_structure er_successor er_exponent]; eexists; reflexivity.
  - intros [|f] x y z; cbn [er_unary eas_structure er_successor er_exponent]; congruence.
  - intros f x x' y y' -> ->. reflexivity.
  - intros [|f] x y; cbn [er_binary eas_structure er_addition er_multiplication]; eexists; reflexivity.
  - intros [|f] x y z w; cbn [er_binary eas_structure er_addition er_multiplication]; congruence.
  - intros f x x' y y' z z' -> -> ->. reflexivity.
  - intros x x' y y' -> ->. reflexivity.
Qed.

Theorem eas_base_laws : er_base_laws eas_structure.
Proof.
  constructor; cbn [eas_structure er_successor er_zero er_equality er_addition
    er_multiplication er_exponent er_order].
  - intros; lia.
  - intros; lia.
  - intros; lia.
  - intros; lia.
  - intros; nia.
  - intros; nia.
  - intros z one e Hz Hs He. subst z. cbn in *. congruence.
  - intros x sx ex esx sum Hsx Hex Hesx Hsum.
    subst sx ex esx sum. rewrite N.pow_succ_r; nia.
  - intros; lia.
  - intros; lia.
Qed.

Theorem eas_formula_induction p : er_formula_induction eas_structure p.
Proof.
  intros rho Hbase Hstep x. induction x using N.peano_ind.
  - apply Hbase. reflexivity.
  - eapply Hstep; [reflexivity|exact IHx].
Qed.

Theorem eas_model (classic : forall P : Prop, ~ ~ P -> P) : er_model eas_structure.
Proof.
  apply er_model_from_value_laws; [exact classic|exact eas_algebra|exact eas_base_laws|].
  intros p _. apply eas_formula_induction.
Qed.

Theorem eas_term_agreement rho t : term_wf TEA t = true -> forall v,
  er_term_denote eas_structure rho t v <-> term_denote rho t = v.
Proof.
  induction t as [n|f|f a IHa|f a IHa b IHb]; intro Hw; intro v.
  - reflexivity.
  - cbn [er_term_denote term_denote eas_structure er_zero]. split; intro H; symmetry; exact H.
  - apply andb_true_iff in Hw as [Hf Ha].
    destruct f as [|[|f]]; try discriminate Hf;
      cbn [er_term_denote term_denote arithmetic_fn1 er_unary eas_structure er_successor er_exponent];
      setoid_rewrite (IHa Ha); split.
    + intros [x [<- H]]. exact H.
    + intro H. exists (term_denote rho a). auto.
    + intros [x [<- H]]. exact H.
    + intro H. exists (term_denote rho a). auto.
  - apply andb_true_iff in Hw as [Hfa Hb]. apply andb_true_iff in Hfa as [Hf Ha].
    destruct f as [|[|f]]; try discriminate Hf;
      cbn [er_term_denote term_denote arithmetic_fn2 er_binary eas_structure er_addition er_multiplication];
      setoid_rewrite (IHa Ha); setoid_rewrite (IHb Hb); split.
    + intros [x [y [<- [<- H]]]]. exact H.
    + intro H. exists (term_denote rho a), (term_denote rho b). auto.
    + intros [x [y [<- [<- H]]]]. exact H.
    + intro H. exists (term_denote rho a), (term_denote rho b). auto.
Qed.

Theorem eas_formula_agreement p : formula_wf TEA p = true -> forall rho,
  er_formula_denote eas_structure rho p <-> formula_denote rho p.
Proof.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp]; intro Hw; intro rho.
  - apply andb_true_iff in Hw as [Ha Hb].
    cbn [er_formula_denote formula_denote eas_structure er_equality].
    setoid_rewrite (eas_term_agreement rho a Ha).
    setoid_rewrite (eas_term_agreement rho b Hb).
    split; [intros [x [y [<- [<- H]]]]; exact H|].
    intro H. exists (term_denote rho a), (term_denote rho b). auto.
  - reflexivity.
  - apply andb_true_iff in Hw as [Hra Hb]. apply andb_true_iff in Hra as [Hr Ha].
    cbn [er_formula_denote formula_denote eas_structure er_order].
    destruct (Nat.eqb r 0); [|reflexivity].
    setoid_rewrite (eas_term_agreement rho a Ha).
    setoid_rewrite (eas_term_agreement rho b Hb).
    split; [intros [x [y [<- [<- H]]]]; exact H|].
    intro H. exists (term_denote rho a), (term_denote rho b). auto.
  - reflexivity.
  - apply andb_true_iff in Hw as [Hp Hq].
    cbn [er_formula_denote formula_denote]. rewrite (IHp Hp), (IHq Hq). reflexivity.
  - cbn [er_formula_denote formula_denote]. rewrite (IHp Hw). reflexivity.
  - cbn [er_formula_denote formula_denote]. split; intros H x;
      apply (IHp Hw); apply H.
Qed.

Theorem ea_standard_sound (classic : forall P : Prop, ~ ~ P -> P) p :
  Provable TEA p -> forall rho, formula_denote rho p.
Proof.
  intros Hp rho. apply (proj1 (eas_formula_agreement p (provable_language Hp) rho)).
  exact (er_provable_sound eas_structure classic (eas_model classic) p Hp rho).
Qed.

Theorem ea_superexp_standard_sound (classic : forall P : Prop, ~ ~ P -> P) phi :
  Provable TEA (ea_superexp_translation phi) ->
  forall rho, predicate_arithmetic_denote rho phi.
Proof.
  intros H rho. apply (proj1 (ea_superexp_translation_standard phi rho)).
  exact (ea_standard_sound classic _ H rho).
Qed.

Theorem ea_double_superexp_standard_sound (classic : forall P : Prop, ~ ~ P -> P) phi :
  Provable TEA (ea_double_superexp_translation phi) ->
  forall rho, predicate_arithmetic_denote rho phi.
Proof.
  intros H rho. apply (proj1 (ea_double_superexp_translation_standard phi rho)).
  exact (ea_standard_sound classic _ H rho).
Qed.

Print Assumptions eas_algebra.
Print Assumptions eas_base_laws.
Print Assumptions eas_model.
Print Assumptions eas_term_agreement.
Print Assumptions eas_formula_agreement.
Print Assumptions ea_standard_sound.
Print Assumptions ea_superexp_standard_sound.
Print Assumptions ea_double_superexp_standard_sound.
