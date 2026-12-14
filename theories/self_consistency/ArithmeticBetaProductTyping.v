(** A product body determines the sort of its actual classifier and the
    two source grades from the same accepted typing rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticTypedSourceProductTyping ArithmeticBoundedQuantifierBlocks
 ArithmeticTypedSourcePackets ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses ArithmeticTypedSourceImageBinders.
Module ArithmeticBetaProductTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Definition sort G P n D A B T F (M:derives G (conditions P)) (V:derives G (typing P n D (pi A B) T))
 (use:forall J f c cv,ext G J f->derives J (Eq (rn f T) (srt c))->derives J (raw (rename_parameters f P) Natural [c;cv])->derives J (rename_formula f F)):derives G F.
Proof.
 pose (W:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ(syntax_bound P));pose (Z:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TPi W R d Z (Succ W) n D _ T (normal_model _ _ M) V)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?X::?K) _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_product) in let args:=constr:([n;D;pi A B;T]) in
 pose (mv:=ArithmeticSourceModelWitnesses.under_block 12 G W X);
 pose proof (ArithmeticRelativeHornArguments.argument (X::K) rule R d Z (Succ W) (ArithmeticNormalizedProgram.slot ty) [Var 0;Var 1;pi (Var 2)(Var 3);srt (Var 10)] args 3 eq_refl (here _ _)) as e;
 pose proof (ArithmeticRelativeHornArguments.external_premise (X::K) rule R d Z (Succ W) (ArithmeticNormalizedProgram.query ty args) 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as nv end.
 eapply (use _ _ (Var 10)(Var 11) mv);[apply symmetry;exact e|exact nv].
Qed.
Definition at_sort G P n D A B T c cv F (M:derives G (conditions P)) (N:derives G (normal P n (pi A B))) (V:derives G (typing P n D (pi A B) T))
 (E:derives G (Eq T (srt c))) (C:derives G (raw P Natural [c;cv]))
 (use:forall J f a av b bv,ext G J f->derives J (comp (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f B)(rn f cv) a av b bv)->derives J (rename_formula f F)):derives G F.
Proof.
 assert (t0:derives G (typing P n D (pi A B)(srt c))) by (eapply ArithmeticFactTransport.transport;[|exact V];repeat first [split|exact tt|exact E|apply eq_reflexivity]).
 pose proof (ArithmeticTypedSourceProductTyping.expose _ _ _ _ _ _ _ _ M N C t0) as g.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact g];unfold raise;eapply (use _ _ (Var 3)(Var 2)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.
End ArithmeticBetaProductTyping.
Print Assumptions ArithmeticBetaProductTyping.sort.
Print Assumptions ArithmeticBetaProductTyping.at_sort.
