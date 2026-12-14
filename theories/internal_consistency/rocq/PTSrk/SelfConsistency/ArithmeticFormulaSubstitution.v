(** Syntactic substitution identities, proved without function extensionality. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality.
Module ArithmeticFormulaSubstitution.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality.
Lemma rename_formula_ext A:forall f g,(forall i,f i=g i)->rename_formula f A=rename_formula g A.
Proof.
 induction A;intros f g E;cbn [rename_formula];f_equal;try(apply rename_term_ext;exact E);auto;
 apply IHA;intros[|i];cbn [lift_rename];auto.
Qed.
Lemma subst_formula_ext A:forall f g,(forall i,f i=g i)->subst_formula f A=subst_formula g A.
Proof.
 induction A;intros f g E;cbn [subst_formula];f_equal;try(apply subst_term_ext;exact E);auto.
 all: apply IHA;intros[|i];cbn [lift_subst];try reflexivity;rewrite E;reflexivity.
Qed.
Lemma subst_formula_identity A:subst_formula Var A=A.
Proof.
 induction A;cbn [subst_formula];rewrite ?subst_term_identity;try congruence;
 f_equal;rewrite <-IHA at 2;apply subst_formula_ext;intros[|i];reflexivity.
Qed.
Lemma subst_rename_formula A:forall f g,
 subst_formula f(rename_formula g A)=subst_formula(fun i=>f(g i))A.
Proof.
 induction A;intros f g;cbn [rename_formula subst_formula];rewrite ?subst_rename_term,?IHA1,?IHA2;
 try reflexivity;f_equal;rewrite IHA;apply subst_formula_ext;intros[|i];reflexivity.
Qed.
Lemma instantiate_lift_shift A:
 inst(Var 0)(rename_formula(lift_rename S)A)=A.
Proof.
 unfold inst;rewrite subst_rename_formula;rewrite <-(subst_formula_identity A) at 2;
 apply subst_formula_ext;intros[|i];reflexivity.
Qed.
End ArithmeticFormulaSubstitution.
Print Assumptions ArithmeticFormulaSubstitution.instantiate_lift_shift.
