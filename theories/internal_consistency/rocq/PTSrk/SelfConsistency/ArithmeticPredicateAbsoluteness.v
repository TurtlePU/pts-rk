(** Bounded predicate-only formulas are absolute on a downward-closed domain,
    as actual EA deduction data. Every quantifier is literally relativized;
    the argument does not leave trace witnesses in the ambient domain. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticFormulaScopes ArithmeticDomainSyntax ArithmeticLogicalDeductions ArithmeticDomainDeductions.
Module ArithmeticPredicateAbsoluteness.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticFormulaScopes.ArithmeticFormulaScopes ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Section Domain.
Variable D:formula.
Variable downward:forall G i j,
  derives G (Imp (domain_at D i) (Imp (Le (Var j) (Var i)) (domain_at D j))).
Definition bounded_absolute A : forall n,predicate_scope n A->forall G,admitted D n G->
  derives G (Iff (embed A) (relativize D (embed A))).
Proof.
  induction A as [a| |A IHA B IHB|A IHA B IHB|A IHA B IHB|b A IHA|b A IHA];
    intros n HS G HG;cbn [predicate_scope] in HS;cbn [embed].
  - rewrite relativize_atom;apply equivalence_refl.
  - apply equivalence_refl.
  - apply equivalence_imp;[apply (IHA n)|apply (IHB n)];tauto||assumption.
  - apply equivalence_and;[apply (IHA n)|apply (IHB n)];tauto||assumption.
  - apply equivalence_or;[apply (IHA n)|apply (IHB n)];tauto||assumption.
  - destruct HS as [Hb HA];cbn [relativize BAll shift_term rename_term].
    apply (all_equivalence D downward n b _ _ G Hb HG);intros H HH;apply (IHA (S n) HA H HH).
  - destruct HS as [Hb HA];cbn [relativize BEx shift_term rename_term].
    apply (ex_equivalence D downward n b _ _ G Hb HG);intros H HH;apply (IHA (S n) HA H HH).
Defined.
End Domain.
End ArithmeticPredicateAbsoluteness.
Print Assumptions ArithmeticPredicateAbsoluteness.bounded_absolute.
