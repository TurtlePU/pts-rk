(** Original worker normality supplies source-output scope in a separate
    fixed model. All bounds depend on the source normality package. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAuxiliaryScope ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal.
Module ArithmeticWorkerSourceScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Definition head_limit P:=invoke Scope [normal_bound P;normal_bound P].
Definition limit P:=Add (syntax_bound P) (head_limit P).
Lemma head_limit_rename P f : rename_term f (head_limit P)=head_limit (rename_parameters f P).
Proof. unfold head_limit;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_rename P f : rename_term f (limit P)=limit (rename_parameters f P).
Proof. unfold limit;cbn [rename_term];rewrite head_limit_rename;reflexivity. Qed.
Definition from_normal G P B R n t (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (CB:derives G (Le (syntax_bound P) B)) (CH:derives G (Le (head_limit P) B))
 (HN:derives G (normal P n t)) : derives G (fact R (Succ B) Scope [n;t]).
Proof.
 eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P) (syntax_bound P) B (syntax_table P) (normal_table P) R n t);
 [exact CB|exact (original_model G P HM)|exact MR|exact (normal_model G P HM)|exact HN|].
 eapply transitive;[|exact CH];apply pair_monotone;[apply reflexive|];apply pair_monotone;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) Lookup [n;t] 0 HN)|].
 apply pair_monotone;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) Lookup [n;t] 1 HN)|apply reflexive].
Defined.
Definition replacement G P B R r n E t v (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (CB:derives G (Le (syntax_bound P) B)) (CH:derives G (Le (head_limit P) B))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (HE:derives G (environment P n E)) : derives G (fact R (Succ B) Scope [n;v]).
Proof. exact (from_normal G P B R n v HM MR CB CH (ArithmeticHereditaryNormal.replace_normal G P r n E t v HM HF HE)). Defined.
Definition application G P B R r n f u v (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (CB:derives G (Le (syntax_bound P) B)) (CH:derives G (Le (head_limit P) B))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
 (NF:derives G (normal P n f)) (NU:derives G (normal P n u)) : derives G (fact R (Succ B) Scope [n;v]).
Proof. exact (from_normal G P B R n v HM MR CB CH (ArithmeticHereditaryNormal.apply_normal G P r n f u v HM HF NF NU)). Defined.
End ArithmeticWorkerSourceScope.
Print Assumptions ArithmeticWorkerSourceScope.from_normal.
Print Assumptions ArithmeticWorkerSourceScope.replacement.
Print Assumptions ArithmeticWorkerSourceScope.application.
