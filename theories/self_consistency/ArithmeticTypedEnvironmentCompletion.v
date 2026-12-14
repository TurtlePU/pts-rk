(** Typed environments additionally carry actual source lookups at every
    index. This bounded completion is constructed from original Context scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticContextLookupModelSyntax ArithmeticContextLookupCoverage.
Module ArithmeticTypedEnvironmentCompletion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition source_total P k C:=ArithmeticContextLookupCoverage.total (syntax_bound P) (syntax_table P) k C.
Definition complete P Q r k C n D E:=And (source_total P k C) (environment P Q r k C n D E).
Lemma source_total_bounded P k C : bounded (source_total P k C).
Proof. apply ArithmeticContextLookupCoverage.total_bounded. Qed.
Lemma complete_bounded P Q r k C n D E : bounded (complete P Q r k C n D E).
Proof. apply bounded_and;[apply source_total_bounded|apply environment_bounded]. Qed.
Lemma source_total_rename P k C f : rename_formula f (source_total P k C)=source_total
 (rename_parameters f P) (rename_term f k) (rename_term f C).
Proof. unfold source_total;rewrite ArithmeticContextLookupCoverage.total_rename;reflexivity. Qed.
Lemma complete_rename P Q r k C n D E f : rename_formula f (complete P Q r k C n D E)=complete
 (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold complete;cbn [rename_formula];rewrite source_total_rename,environment_rename;reflexivity. Qed.
Lemma source_total_subst P k C f : subst_formula f (source_total P k C)=source_total
 (subst_parameters f P) (subst_term f k) (subst_term f C).
Proof. unfold source_total;rewrite ArithmeticContextLookupCoverage.total_subst;reflexivity. Qed.
Lemma complete_subst P Q r k C n D E f : subst_formula f (complete P Q r k C n D E)=complete
 (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold complete;cbn [subst_formula];rewrite source_total_subst,environment_subst;reflexivity. Qed.
Definition from_context G P Q B R r k C n D E
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (CB:derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit B) (syntax_bound P)))
 (HC:derives G (fact R (Succ B) ArithmeticCheckerProgram.Context [k;C]))
 (HE:derives G (environment P Q r k C n D E)) : derives G (complete P Q r k C n D E).
Proof. apply and_intro;[eapply ArithmeticContextLookupCoverage.from_context;
 [exact MR|exact (original_model G P MP)|exact CB|exact HC]|exact HE]. Defined.
End ArithmeticTypedEnvironmentCompletion.
Print Assumptions ArithmeticTypedEnvironmentCompletion.from_context.
