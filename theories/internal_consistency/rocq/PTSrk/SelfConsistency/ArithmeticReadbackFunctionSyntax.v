(** Joint bounded uniqueness property for normal and atomic readback.
    Induction is on the first literal certificate code, not on an output
    size or an assumed successful normalization bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticQueryPairSyntax.
Module ArithmeticReadbackFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticQueryPairSyntax.ArithmeticQueryPairSyntax.
Definition op (normal:bool):=if normal then ReadN else ReadA.
Definition one_at normal V T n d:=at_code Certificate (op normal) (op normal) Agreement V T n d.
Definition both_at V T n d:=And (one_at true V T n d) (one_at false V T n d).
Definition property V T n:=both_at (shift_term V) (shift_term T) (shift_term n) (Var 0).
Lemma both_bounded V T n d : bounded (both_at V T n d).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma one_rename normal V T n d f : rename_formula f (one_at normal V T n d)=
  one_at normal (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f d).
Proof. apply at_rename. Qed.
Lemma both_rename V T n d f : rename_formula f (both_at V T n d)=
  both_at (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f d).
Proof. unfold both_at;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma one_subst normal V T n d s : subst_formula s (one_at normal V T n d)=
  one_at normal (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s d).
Proof. apply at_subst. Qed.
Lemma both_subst V T n d s : subst_formula s (both_at V T n d)=
  both_at (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s d).
Proof. unfold both_at;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst V T n d : inst d (property V T n)=both_at V T n d.
Proof. unfold property,inst;rewrite both_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T n f : rename_formula (lift_rename f) (property V T n)=
  property (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite both_rename,!ArithmeticFormulaActions.ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma past_property V T n : past (property V T n)=before (property (shift_term V) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_one G normal V T k t d e u v (HU:derives G (one_at normal V T (Succ V) d))
  (HF:derives G (fact T (Succ V) (slot (op normal)) [k;t;d;u]))
  (HK:derives G (fact T (Succ V) (slot (op normal)) [k;t;e;v])) : derives G (Eq u v).
Proof. exact (use_at G Certificate (op normal) (op normal) Agreement V T d t k e u v HU HF HK). Defined.
Definition prior_one G normal V T n d a (HP:derives G (before (property V T n) d))
  (HA:derives G (Le (Succ a) d)) : derives G (one_at normal V T n a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;
  destruct normal;[eapply and_left|eapply and_right];exact H. Defined.
End ArithmeticReadbackFunctionSyntax.
Print Assumptions ArithmeticReadbackFunctionSyntax.use_one.
Print Assumptions ArithmeticReadbackFunctionSyntax.prior_one.
