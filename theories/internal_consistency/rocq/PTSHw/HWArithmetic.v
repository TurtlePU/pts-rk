(** Translate the functional EA language used by PTSrk deductions into Hw.TEA.
    The predicate sentence for the transfer is a separate translation. *)
From Stdlib Require Import Bool.Bool Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext TheoryPropositionalSeeds
  EAHilbertMM0Bridge EAHilbertDelta0 EAMM0LogicalRules.
Module Import Source := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Local Abbreviation EA := Theories.TEA.
Import ListNotations.

Fixpoint encode_term (t : Source.term) : Syntax.term :=
  match t with
  | Var i => Syntax.Var i | Zero => zero | Succ u => succ (encode_term u)
  | Add u v => add (encode_term u) (encode_term v)
  | Mul u v => mul (encode_term u) (encode_term v) | Exp u => exp2 (encode_term u)
  end.

Definition falsum := Syntax.Not (Syntax.Eq zero zero).
Fixpoint encode (p : Source.formula) : Syntax.formula :=
  match p with
  | Eq a b => Syntax.Eq (encode_term a) (encode_term b)
  | Le a b => le (encode_term a) (encode_term b)
  | Bot => falsum | Imp a b => Syntax.Imp (encode a) (encode b)
  | And a b => Syntax.And (encode a) (encode b)
  | Or a b => Syntax.Or (encode a) (encode b)
  | All a => Syntax.All (encode a) | Ex a => Syntax.Ex (encode a)
  end.

Lemma term_language t : term_wf EA (encode_term t) = true.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.

Lemma language p : formula_wf EA (encode p) = true.
Proof. induction p; cbn; now rewrite ?term_language, ?IHp, ?IHp1, ?IHp2. Qed.

Lemma term_rename f t : encode_term (rename_term f t) = Syntax.ren_term f (encode_term t).
Proof. induction t; cbn; rewrite ?IHt, ?IHt1, ?IHt2; reflexivity. Qed.

Lemma formula_rename p f : encode (rename_formula f p) = Syntax.ren f (encode p).
Proof. revert f; induction p; intro f; cbn; rewrite ?term_rename, ?IHp, ?IHp1, ?IHp2; reflexivity. Qed.

Lemma term_substitute t f :
  encode_term (Source.subst_term f t) = Syntax.subst_term (fun i => encode_term (f i)) (encode_term t).
Proof. induction t; cbn; rewrite ?IHt, ?IHt1, ?IHt2; reflexivity. Qed.

Lemma substitute p f : encode (subst_formula f p) = Syntax.subst (fun i => encode_term (f i)) (encode p).
Proof.
  revert f; induction p; intro f; cbn; rewrite ?term_substitute, ?IHp, ?IHp1, ?IHp2; try reflexivity.
  all: unfold Syntax.Ex; repeat match goal with |- Syntax.All _ = Syntax.All _ => f_equal | |- Syntax.Not _ = Syntax.Not _ => f_equal end; apply Syntax.subst_ext; intros [|i]; cbn; try reflexivity; apply term_rename.
Qed.

Lemma instance_formula t p : encode (inst t p) = Syntax.subst0 (encode_term t) (encode p).
Proof. unfold inst, Syntax.subst0; rewrite substitute; apply Syntax.subst_ext; intros [|i]; reflexivity. Qed.

Lemma bounded_formula p : Source.bounded p -> ea_mm0_delta0 (encode p).
Proof.
  intro bounded_p; induction bounded_p; cbn [encode].
  - apply EAMD_eq; apply term_language.
  - apply EAMD_le; apply term_language.
  - apply EAMD_not, EAMD_eq; reflexivity.
  - now apply EAMD_im.
  - apply EAMD_not, EAMD_im; auto using EAMD_not.
  - apply EAMD_im; auto using EAMD_not.
  - unfold BAll, shift_term; cbn [encode]; rewrite term_rename; apply eamm_d0_all_shifted; auto using term_language.
  - unfold BEx, shift_term; cbn [encode]; rewrite term_rename; apply eamm_d0_ex_shifted; auto using term_language.
Qed.

(** All ten arithmetical axiom schemes and the entire bounded induction scheme.
    The Hw normalization lemma covers bounded existentials in induction bodies. *)
Theorem arithmetic_axiom p : ElementaryArithmetic.ElementaryArithmetic.axiom p -> Provable EA (encode p).
Proof.
  intros ax; destruct ax.
  - cbn [Source.Not encode]. apply (ea_logic_compose (q := theory_false)).
    + eapply D_MP; [apply theory_provable_not_imfalse|].
      * cbn; now rewrite term_language.
      * eapply (eamm_axiom (EABase 1 (encode_term t) zero)); [reflexivity|cbn; now rewrite term_language].
    + apply theory_provable_explosion; reflexivity.
  - apply (eamm_axiom (EABase 2 (encode_term s) (encode_term t))); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 3 (encode_term t) zero)); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 4 (encode_term s) (encode_term t))); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 5 (encode_term t) zero)); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 6 (encode_term s) (encode_term t))); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 7 zero zero)); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 8 (encode_term t) zero)); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 9 (encode_term t) zero)); [reflexivity|apply language].
  - apply (eamm_axiom (EABase 10 (encode_term s) (encode_term t))); [reflexivity|apply language].
  - cbn [encode]; rewrite instance_formula, substitute.
    replace (Syntax.subst (fun i => encode_term (ElementaryArithmetic.ElementaryArithmetic.next_subst i)) (encode A))
      with (Syntax.subst succ_subst (encode A)) by (apply Syntax.subst_ext; intros [|i]; reflexivity).
    apply eamm_mm0_induction, bounded_formula; assumption.
Qed.
Print Assumptions arithmetic_axiom.
