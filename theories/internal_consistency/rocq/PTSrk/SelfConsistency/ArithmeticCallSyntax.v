(** The unchanged call constructors commute with arithmetic substitutions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticCheckerProgram.
Module ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Lemma numeral_subst n f : subst_term f (numeral n)=numeral n.
Proof. induction n;cbn [numeral subst_term];congruence. Qed.
Lemma numeral_rename n f : rename_term f (numeral n)=numeral n.
Proof. induction n;cbn [numeral rename_term];congruence. Qed.
Lemma pair_subst x y f : subst_term f (pair_term x y)=pair_term (subst_term f x) (subst_term f y).
Proof. unfold pair_term;cbn [subst_term];rewrite numeral_subst;reflexivity. Qed.
Lemma pair_rename x y f : rename_term f (pair_term x y)=pair_term (rename_term f x) (rename_term f y).
Proof. unfold pair_term;cbn [rename_term];rewrite numeral_rename;reflexivity. Qed.
Lemma tuple_subst xs f : subst_term f (tuple_term xs)=tuple_term (map (subst_term f) xs).
Proof. induction xs;cbn [tuple_term map subst_term];[reflexivity|rewrite pair_subst,IHxs;reflexivity]. Qed.
Lemma tuple_rename xs f : rename_term f (tuple_term xs)=tuple_term (map (rename_term f) xs).
Proof. induction xs;cbn [tuple_term map rename_term];[reflexivity|rewrite pair_rename,IHxs;reflexivity]. Qed.
Lemma invoke_subst op xs f : subst_term f (invoke op xs)=invoke op (map (subst_term f) xs).
Proof. unfold invoke;rewrite pair_subst,numeral_subst,tuple_subst;reflexivity. Qed.
Lemma invoke_rename op xs f : rename_term f (invoke op xs)=invoke op (map (rename_term f) xs).
Proof. unfold invoke;rewrite pair_rename,numeral_rename,tuple_rename;reflexivity. Qed.
End ArithmeticCallSyntax.
Print Assumptions ArithmeticCallSyntax.invoke_subst.
Print Assumptions ArithmeticCallSyntax.invoke_rename.
