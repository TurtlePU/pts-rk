(** Literal relativization of EVERY first-order quantifier. A unary domain
    is represented by a formula with all its free variables replaced by the
    selected argument. There are no new predicate or function primitives. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution.
Module ArithmeticDomainSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution.
Lemma rename_formula_comp A : forall f g,
  rename_formula f (rename_formula g A)=rename_formula (fun i=>f (g i)) A.
Proof.
  induction A;intros f g;cbn [rename_formula];rewrite ?rename_term_comp,?IHA1,?IHA2;
    try reflexivity;f_equal;rewrite IHA;apply rename_formula_ext;intros [|i];reflexivity.
Qed.
Lemma variables_substitution A : forall f,
  subst_formula (fun i=>Var (f i)) A=rename_formula f A.
Proof.
  assert (HT:forall t f,subst_term (fun i=>Var (f i)) t=rename_term f t).
  { intro t;induction t;intro f;cbn [subst_term rename_term];rewrite ?IHt,?IHt1,?IHt2;reflexivity. }
  induction A;intro f;cbn [subst_formula rename_formula];rewrite ?HT,?IHA1,?IHA2;
    try reflexivity;f_equal;rewrite <-IHA;apply subst_formula_ext;intros [|i];reflexivity.
Qed.
Lemma inst_variable A j : inst (Var j) A=
  rename_formula (fun i=>match i with 0=>j|S i=>i end) A.
Proof. unfold inst;rewrite <-variables_substitution;apply subst_formula_ext;intros [|i];reflexivity. Qed.
Definition domain_at D i:=rename_formula (fun _=>i) D.
Lemma at_rename D i f : rename_formula f (domain_at D i)=domain_at D (f i).
Proof. unfold domain_at;apply rename_formula_comp. Qed.
Lemma at_inst D i j : inst (Var j) (domain_at D i)=domain_at D (match i with 0=>j|S k=>k end).
Proof. rewrite inst_variable;apply at_rename. Qed.
Fixpoint relativize D A:=match A with
  | Eq s t=>Eq s t|Le s t=>Le s t|Bot=>Bot
  | Imp A B=>Imp (relativize D A) (relativize D B)
  | And A B=>And (relativize D A) (relativize D B)
  | Or A B=>Or (relativize D A) (relativize D B)
  | All A=>All (Imp (domain_at D 0) (relativize D A))
  | Ex A=>Ex (And (domain_at D 0) (relativize D A)) end.
Lemma relativize_rename D A : forall f,
  rename_formula f (relativize D A)=relativize D (rename_formula f A).
Proof. induction A;intro f;cbn [relativize rename_formula];rewrite ?IHA1,?IHA2,?IHA,?at_rename;
  reflexivity. Qed.
Lemma relativize_atom D a : relativize D (embed_atom a)=embed_atom a.
Proof. destruct a;reflexivity. Qed.
End ArithmeticDomainSyntax.
Print Assumptions ArithmeticDomainSyntax.at_rename.
Print Assumptions ArithmeticDomainSyntax.at_inst.
Print Assumptions ArithmeticDomainSyntax.relativize_rename.
