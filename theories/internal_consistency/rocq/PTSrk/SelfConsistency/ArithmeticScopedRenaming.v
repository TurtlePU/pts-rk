(** Renaming depends only on the explicitly bounded free variables. This
    identifies the literal unary domain formula with its zero-variable use. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticFormulaScopes ArithmeticDomainSyntax ArithmeticClauseFormula.
Module ArithmeticScopedRenaming.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaScopes.ArithmeticFormulaScopes
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.
Lemma term_local t : forall n f g,term_bound t<=n->
  (forall i,i<n->f i=g i)->rename_term f t=rename_term g t.
Proof.
  induction t as [i| |t IH|s IHs t IHt|s IHs t IHt|t IH];
    intros k f g H E;cbn [term_bound] in H;cbn [rename_term].
  - f_equal;apply E;lia.
  - reflexivity.
  - f_equal;exact (IH k f g H E).
  - f_equal;[apply IHs with (n:=k)|apply IHt with (n:=k)];assumption||lia.
  - f_equal;[apply IHs with (n:=k)|apply IHt with (n:=k)];assumption||lia.
  - f_equal;exact (IH k f g H E).
Qed.
Lemma formula_local A : forall n f g,formula_scope n A->
  (forall i,i<n->f i=g i)->rename_formula f A=rename_formula g A.
Proof.
  induction A;intros n f g H E;cbn [formula_scope] in H;cbn [rename_formula].
  - f_equal;apply term_local with (n:=n);tauto.
  - f_equal;apply term_local with (n:=n);tauto.
  - reflexivity.
  - f_equal;[apply IHA1 with (n:=n)|apply IHA2 with (n:=n)];tauto.
  - f_equal;[apply IHA1 with (n:=n)|apply IHA2 with (n:=n)];tauto.
  - f_equal;[apply IHA1 with (n:=n)|apply IHA2 with (n:=n)];tauto.
  - f_equal;eapply IHA;[exact H|intros [|i] Hi;cbn [lift_rename];[reflexivity|f_equal;apply E;lia]].
  - f_equal;eapply IHA;[exact H|intros [|i] Hi;cbn [lift_rename];[reflexivity|f_equal;apply E;lia]].
Qed.
Lemma identity A : rename_formula (fun i=>i) A=A.
Proof. rewrite <-variables_substitution;apply subst_formula_identity. Qed.
Theorem unary_zero D : formula_scope 1 D->domain_at D 0=D.
Proof.
  intro H;unfold domain_at;rewrite <-(identity D) at 2.
  eapply formula_local;[exact H|intros i Hi;assert (i=0) by lia;subst;reflexivity].
Qed.
End ArithmeticScopedRenaming.
Print Assumptions ArithmeticScopedRenaming.formula_local.
Print Assumptions ArithmeticScopedRenaming.unary_zero.
