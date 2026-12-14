(** Exact Ackermann membership syntax over the unchanged EA language.
    Membership is the existing width-one field graph with output one. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas.
Unset Implicit Arguments.

Definition eaa_member_formula (i a : term) := bit_formula a i one.
Definition eaa_member_template := eaa_member_formula (Var 0) (Var 1).

Theorem eaa_member_delta0 i a :
  term_wf TEA i = true -> term_wf TEA a = true ->
  delta0b TEA (eaa_member_formula i a) = true.
Proof. intros Hi Ha. apply bit_formula_delta0; assumption || reflexivity. Qed.

Theorem eaa_member_scoped n i a :
  scoped_term n i = true -> scoped_term n a = true ->
  scoped n (eaa_member_formula i a) = true.
Proof. intros Hi Ha. apply bit_formula_scoped; assumption || reflexivity. Qed.

Theorem eaa_member_ren f i a :
  ren f (eaa_member_formula i a) =
  eaa_member_formula (ren_term f i) (ren_term f a).
Proof. unfold eaa_member_formula. rewrite bit_formula_ren. reflexivity. Qed.

Theorem eaa_member_subst sigma i a :
  subst sigma (eaa_member_formula i a) =
  eaa_member_formula (subst_term sigma i) (subst_term sigma a).
Proof. unfold eaa_member_formula. rewrite bit_formula_subst. reflexivity. Qed.

Definition eaa_equal_bits_formula (a b bound : term) :=
  bounded_forall bound
    (Iff (eaa_member_formula (Var 0) (ren_term S a))
      (eaa_member_formula (Var 0) (ren_term S b))).

(** Variable zero is the common numeric bound. All quantifiers in this
    induction predicate are explicitly bounded. *)
Definition eaa_extensionality_predicate :=
  bounded_forall (Var 0) (bounded_forall (Var 1)
    (Imp (eaa_equal_bits_formula (Var 1) (Var 0) (Var 2))
      (Eq (Var 1) (Var 0)))).

Theorem eaa_extensionality_predicate_delta0 :
  delta0b TEA eaa_extensionality_predicate = true.
Proof. reflexivity. Qed.
Theorem eaa_extensionality_predicate_scoped :
  scoped 1 eaa_extensionality_predicate = true.
Proof. reflexivity. Qed.

Print Assumptions eaa_member_delta0.
Print Assumptions eaa_member_scoped.
Print Assumptions eaa_member_subst.
Print Assumptions eaa_extensionality_predicate_delta0.
