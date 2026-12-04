(** Product and lambda introduction in the fixed typing observer. Quotation
    of the actual computed declaration is constructed once per rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticArgumentPruning
 ArithmeticTypingLocalConstructors ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax
 ArithmeticBinaryConstructors ArithmeticFusedZeroTypedApplication.
Module ArithmeticFusedZeroBinderTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Ltac promote H :=
 let V:=fresh "lifted" in pose proof (renaming _ _ Datatypes.S H) as V;
 unfold ArithmeticFusedZeroTypedApplication.grade,ArithmeticNormalizedProgram.query in V;
 repeat first [rewrite conditions_rename in V|rewrite typing_rename in V|rewrite fact_rename in V
 |rewrite ArithmeticHereditaryNormalSyntax.normal_rename in V|rewrite ArithmeticBinaryConstructors.binary_rename in V
 |rewrite ArithmeticArgumentPruning.unary_rename in V|rewrite ArithmeticCallSyntax.invoke_rename in V
 |progress cbn [rename_formula rename_term map] in V];apply under;exact V.
Section Typing.
Context (G:list formula) (Q:parameters) (n D X Y t a av b bv H:term)
 (MQ:derives G (conditions Q))
 (QS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound Q)))
 (QN:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound Q)))
 (BN:derives G (Le n H)) (BX:derives G (Le X H))
 (NX:derives G (ArithmeticHereditaryNormalSyntax.normal Q n X))
 (TA:derives G (typing Q n D X (unary TSort a)))
 (TB:derives G (typing Q (Succ n) (binary GExtend D X) Y (unary TSort b)))
 (NA:derives G (ArithmeticFusedZeroTypedApplication.grade Q a av))
 (NB:derives G (ArithmeticFusedZeroTypedApplication.grade Q b bv)).
Definition product c cv (NC:derives G (ArithmeticFusedZeroTypedApplication.grade Q c cv))
 (MX:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Maximum [Succ av;bv;cv]))
 (ST:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TPi X Y;unary TSort c]) (normal_bound Q))):
 derives G (typing Q n D (binary TPi X Y) (unary TSort c)).
Proof.
 pose proof (ArithmeticFusedDomainQuotation.quote G Q H n X MQ QS QN BN BX NX) as ex.
 eapply ex_elim;[exact ex|]. unfold shift_formula;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (ArithmeticTypingLocalConstructors.product _ _ _ _ _ (shift_term n) (shift_term D) (shift_term X) (shift_term Y) (shift_term X) (Var 0)
 (shift_term a) (shift_term av) (shift_term b) (shift_term bv) (shift_term c) (shift_term cv)).
 - eapply (normal_model _ (rename_parameters Datatypes.S Q));promote MQ.
 - eapply (original_model _ (rename_parameters Datatypes.S Q));promote MQ.
 - promote TA.
 - do 2 eapply and_right;apply here.
 - promote TB.
 - promote NA.
 - promote NB.
 - promote NC.
 - promote MX.
 - promote ST.
Defined.
Definition lambda (NY:derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) Y))
 (Tt:derives G (typing Q (Succ n) (binary GExtend D X) t Y))
 (ST:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TLam X t;binary TPi X Y]) (normal_bound Q))):
 derives G (typing Q n D (binary TLam X t) (binary TPi X Y)).
Proof.
 pose proof (ArithmeticFusedDomainQuotation.quote G Q H n X MQ QS QN BN BX NX) as ex.
 eapply ex_elim;[exact ex|]. unfold shift_formula;rewrite typing_rename,!ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticTypingLocalConstructors.lambda _ _ _ _ _ (shift_term n) (shift_term D) (shift_term X) (shift_term t) (shift_term X) (shift_term Y)
 (Var 0) (shift_term a) (shift_term av) (shift_term b) (shift_term bv)).
 - eapply (normal_model _ (rename_parameters Datatypes.S Q));promote MQ.
 - eapply (original_model _ (rename_parameters Datatypes.S Q));promote MQ.
 - promote TA.
 - do 2 eapply and_right;apply here.
 - promote TA.
 - promote TB.
 - promote NY.
 - promote Tt.
 - promote NA.
 - promote NB.
 - promote ST.
Defined.
End Typing.
End ArithmeticFusedZeroBinderTyping.
Print Assumptions ArithmeticFusedZeroBinderTyping.product.
Print Assumptions ArithmeticFusedZeroBinderTyping.lambda.
