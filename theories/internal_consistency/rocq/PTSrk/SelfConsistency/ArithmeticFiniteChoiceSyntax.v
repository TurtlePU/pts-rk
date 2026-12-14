(** Bounded matrices for collecting a finite family of bounded witnesses.
    R has value in variable 0, row index in variable 1, then free parameters. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticDomainSyntax
  ArithmeticInductionSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.
Module ArithmeticFiniteChoiceSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Definition insert2 R := rename_formula (lift_rename (lift_rename S)) R.
Definition line R T b V := BEx (shift_term V)
  (And (digitF (shift_term (shift_term T)) (shift_term (shift_term b)) (Var 1) (Var 0)) R).
Definition rows R T b V n := before (line R T b V) n.
Definition offers R V n := before (BEx (shift_term V) R) n.
Definition collection R V n := BEx (Exp (Mul (Succ V) n))
  (And (Le (Succ (Var 0)) (Exp (Mul (Succ (shift_term V)) (shift_term n))))
    (rows (insert2 R) (Var 0) (Succ (shift_term V)) (shift_term V) (shift_term n))).
Lemma insert2_subst R s : subst_formula (lift_subst (lift_subst (lift_subst s))) (insert2 R)=
  insert2 (subst_formula (lift_subst (lift_subst s)) R).
Proof.
  unfold insert2;rewrite subst_rename_formula,rename_subst_formula;apply subst_formula_ext.
  intros [|[|i]];cbn [lift_rename lift_subst rename_term];try reflexivity.
  rewrite !rename_shift;reflexivity.
Qed.
Lemma insert2_inst R t : subst_formula (lift_subst (lift_subst (replace_zero t))) (insert2 R)=R.
Proof.
  unfold insert2;rewrite subst_rename_formula;rewrite <-(subst_formula_identity R) at 2.
  apply subst_formula_ext;intros [|[|i]];reflexivity.
Qed.
Lemma insert2_next R : subst_formula (lift_subst (lift_subst next_subst)) (insert2 R)=insert2 R.
Proof.
  unfold insert2;rewrite subst_rename_formula;rewrite <-variables_substitution.
  apply subst_formula_ext;intros [|[|i]];reflexivity.
Qed.
Lemma before_subst A t s : subst_formula s (before A t)=
  before (subst_formula (lift_subst s) A) (subst_term s t).
Proof. unfold before,BAll;cbn [subst_formula subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma line_subst R T b V s : subst_formula (lift_subst s) (line R T b V)=
  line (subst_formula (lift_subst (lift_subst s)) R) (subst_term s T) (subst_term s b) (subst_term s V).
Proof.
  unfold line,BEx;cbn [subst_formula subst_term lift_subst];rewrite bounded_digit_subst.
  cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity.
Qed.
Lemma rows_subst R T b V n s : subst_formula s (rows R T b V n)=
  rows (subst_formula (lift_subst (lift_subst s)) R)
    (subst_term s T) (subst_term s b) (subst_term s V) (subst_term s n).
Proof. unfold rows;rewrite before_subst,line_subst;reflexivity. Qed.
Lemma offers_subst R V n s : subst_formula s (offers R V n)=
  offers (subst_formula (lift_subst (lift_subst s)) R) (subst_term s V) (subst_term s n).
Proof. unfold offers;rewrite before_subst;unfold BEx;cbn [subst_formula subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma collection_subst R V n s : subst_formula s (collection R V n)=
  collection (subst_formula (lift_subst (lift_subst s)) R) (subst_term s V) (subst_term s n).
Proof.
  unfold collection,BEx;cbn [subst_formula subst_term lift_subst];rewrite rows_subst,insert2_subst.
  cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity.
Qed.
Lemma line_bounded R T b V : bounded R->bounded (line R T b V).
Proof. intro H;unfold line;apply bounded_ex,bounded_and;[apply digit_bounded|exact H]. Qed.
Lemma rows_bounded R T b V n : bounded R->bounded (rows R T b V n).
Proof. intro H;unfold rows,before;apply bounded_all,bounded_imp;[constructor|apply line_bounded,H]. Qed.
Lemma offers_bounded R V n : bounded R->bounded (offers R V n).
Proof. intro H;unfold offers,before;apply bounded_all,bounded_imp;[constructor|apply bounded_ex,H]. Qed.
Lemma collection_bounded R V n : bounded R->bounded (collection R V n).
Proof. intro H;unfold collection;apply bounded_ex,bounded_and;[constructor|apply rows_bounded,rename_bounded,H]. Qed.
End ArithmeticFiniteChoiceSyntax.
Print Assumptions ArithmeticFiniteChoiceSyntax.collection_subst.
Print Assumptions ArithmeticFiniteChoiceSyntax.collection_bounded.
