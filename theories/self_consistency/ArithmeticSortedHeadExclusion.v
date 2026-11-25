(** The auxiliary Typing table has no lambda at a sort classifier.
    It also has no universe or product at a product classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticTypingInversion ArithmeticTypingLeafValues ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticSortedHeadExclusion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation sort:=(unary TSort).
Local Ltac classifier rule args xs:=
 let e:=fresh "E" in match goal with |-derives (?A::?K) _=>pose proof (ArithmeticRelativeHornArguments.argument (A::K) rule _ _ _ _ (slot Typing) args xs 3 eq_refl (here K A)) as e end;
 cbn [nth] in e;unfold up in e;rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in e;
 eapply ArithmeticTreeDeductions.unary_distinct;[|exact e];discriminate.
Theorem lambda G P n D a b g (M:derives G (conditions P)) (T:derives G (typing P n D (lam a b)(sort g))):derives G Bot.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam _ _ _ _ _ n D _ (sort g) (normal_model _ _ M) T)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 classifier typing_lambda [Var 0;Var 1;lam (Var 2)(Var 3);Pi (Var 4)(Var 5)] [n;D;lam a b;sort g].
Qed.
Theorem product G P n D a b U V (M:derives G (conditions P)) (T:derives G (typing P n D (Pi a b)(Pi U V))):derives G Bot.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D _ (Pi U V) (normal_model _ _ M) T)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 classifier typing_product [Var 0;Var 1;Pi (Var 2)(Var 3);sort (Var 10)] [n;D;Pi a b;Pi U V].
Qed.
Theorem universe G P n D a U V (M:derives G (conditions P)) (T:derives G (typing P n D (sort a)(Pi U V))):derives G Bot.
Proof. eapply ArithmeticTreeDeductions.unary_distinct;[|exact (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ M) T)];discriminate. Qed.
End ArithmeticSortedHeadExclusion.
Print Assumptions ArithmeticSortedHeadExclusion.lambda.
Print Assumptions ArithmeticSortedHeadExclusion.product.
