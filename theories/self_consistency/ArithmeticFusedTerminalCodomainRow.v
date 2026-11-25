(** The five old facts used by the terminal codomain square are literal
    premises of normalized application. A finite descent row can be used
    directly by including its recursive table in the original least model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticPositiveMonotonicity
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingRowDescent ArithmeticFusedTerminalCodomain.
Module ArithmeticFusedTerminalCodomainRow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation app:=ArithmeticNormalizedProgram.typing_application.
Local Abbreviation ty:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
Local Abbreviation rd:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN).
Definition fields O:=ArithmeticFusedTerminalCodomain.premises (up_parameters 15 O)
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 11)
 (Var 6) (Var 14) (Var 13) (Var 7) (Var 8).
Definition extract G O L x
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) L (Succ (normal_bound O)) x))
 (use:forall op xs,derives G (fact (up 15 L) (up 15 (Succ (normal_bound O))) op xs)->
   derives G (fact (up 15 (normal_table O)) (up 15 (Succ (normal_bound O))) op xs)):
 derives G (fields O).
Proof.
 assert (p:forall (i:nat) (op:opcode) (xs:list term),
   i<length (ArithmeticRelativeHornSyntax.recursive app)->
   nth i (ArithmeticRelativeHornSyntax.recursive app) Zero=invoke op xs->
   derives G (fact (up 15 (normal_table O)) (up 15 (Succ (normal_bound O))) op xs)).
 { intros i op xs hi he;apply use;
   exact (ArithmeticRelativeHornArguments.recursive_premise G app (syntax_table O) (Succ (syntax_bound O))
    L (Succ (normal_bound O)) x i op xs hi he matrix). }
 apply and_intro;[exact (p 0 ty [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl)|].
 apply and_intro;[exact (p 4 ty [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 5;unary TSort (Var 11)] ltac:(cbn;lia) eq_refl)|].
 apply and_intro;[exact (p 7 rd [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl)|].
 apply and_intro.
 - exact (ArithmeticRelativeHornArguments.external_premise G app (syntax_table O) (Succ (syntax_bound O)) L (Succ (normal_bound O))
   x 2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl matrix).
 - exact (p 8 rd [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl).
Defined.
Definition original G O x
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) (normal_table O) (Succ (normal_bound O)) x)):
 derives G (fields O).
Proof. eapply extract;[exact matrix|intros op xs h;exact h]. Defined.
Definition descent G O L x j T
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) L (Succ (normal_bound O)) x))
 (model:derives G (conditions (up_parameters 15 O)))
 (pool:derives G (ArithmeticTypingRowDescent.state (up_parameters 15 O) j T (up 15 L))):
 derives G (fields O).
Proof.
 eapply extract;[exact matrix|intros op xs h].
 apply and_intro;[exact (and_left _ _ _ h)|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact (ArithmeticTypingRowDescent.original_rows _ _ _ _ _ model pool)|
 exact (and_left _ _ _ h)|exact (and_right _ _ _ h)].
Defined.
End ArithmeticFusedTerminalCodomainRow.
Print Assumptions ArithmeticFusedTerminalCodomainRow.original.
Print Assumptions ArithmeticFusedTerminalCodomainRow.descent.
