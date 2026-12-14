(** Bounded witnesses for a selected source declaration and both of its
    prices. The replacement product in its actual shorter context uses
    the very same sort and numeral codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedPathDeclarationProductReceipt.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation sn:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation get Z C k U:=(fact(syntax_table Z)(Succ(syntax_bound Z))Lookup[C;k;U]).
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition fields Z n k C D L H g U V a i b j:=And(get Z C k(pi U V))(And(ty Z(Succ n)C(pi U V)(srt g))
 (And(ranks Z(Succ n)C U V a i b j)(ranks Z n D L H a i b j))).
Lemma fields_ren Z n k C D L H g U V a i b j f:rename_formula f(fields Z n k C D L H g U V a i b j)=
 fields(rename_parameters f Z)(rn f n)(rn f k)(rn f C)(rn f D)(rn f L)(rn f H)(rn f g)(rn f U)(rn f V)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold fields;cbn[rename_formula];rewrite fact_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticRankedLookupInterfaces.grades_ren;cbn[map];rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma fields_sub Z n k C D L H g U V a i b j f:subst_formula f(fields Z n k C D L H g U V a i b j)=
 fields(subst_parameters f Z)(sn f n)(sn f k)(sn f C)(sn f D)(sn f L)(sn f H)(sn f g)(sn f U)(sn f V)(sn f a)(sn f i)(sn f b)(sn f j).
Proof. unfold fields,ranks,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn[subst_formula];rewrite !fact_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Definition receipt Z n k C D L H g:=ArithmeticBoundedQuantifierBlocks.exists_block 6(Add(syntax_bound Z)(normal_bound Z))
 (fields(up_parameters 6 Z)(up 6 n)(up 6 k)(up 6 C)(up 6 D)(up 6 L)(up 6 H)(up 6 g)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma receipt_ren Z n k C D L H g f:rename_formula f(receipt Z n k C D L H g)=receipt(rename_parameters f Z)(rn f n)(rn f k)(rn f C)(rn f D)(rn f L)(rn f H)(rn f g).
Proof. unfold receipt;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G Z n k C D L H g U V a i b j (h:derives G(fields Z n k C D L H g U V a i b j)):derives G(receipt Z n k C D L H g).
Proof.
 pose(gr:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))). pose(A:=and_left _ _ _ gr). pose(B:=and_right _ _ _ gr).
 eapply(ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun x=>match x with 0=>j|1=>b|2=>i|3=>a|4=>V|_=>U end)).
 - intros [|[|[|[|[|[|t]]]]]] qt;try lia.
   all:first[eapply transitive;[apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ Natural [b;j]1(and_right _ _ _ B))|exact(field_bound _ _ _ Natural [b;j]0(and_right _ _ _ B))|
   exact(field_bound _ _ _ Natural [a;i]1(and_right _ _ _ A))|exact(field_bound _ _ _ Natural [a;i]0(and_right _ _ _ A))]|apply ArithmeticAdditionCancellation.extend_right]|
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 2(and_left _ _ _ B))|exact(field_bound _ _ _ _ _ 2(and_left _ _ _ A))]|apply ArithmeticDigitBounds.extend_left]].
 - rewrite fields_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Qed.
Definition open0 G Z n k C D L H g X (proof:derives G(receipt Z n k C D L H g))
 (use:forall J f U V a i b j,mv G J f->derives J(fields(rename_parameters f Z)(rn f n)(rn f k)(rn f C)(rn f D)(rn f L)(rn f H)(rn f g)U V a i b j)->derives J(rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact proof];unfold ArithmeticQuantifierBlocks.raise;
 eapply(use _ (fun i=>6+i)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 6 G(Add(syntax_bound Z)(normal_bound Z))_));apply here. Qed.
End ArithmeticFusedPathDeclarationProductReceipt.
Print Assumptions ArithmeticFusedPathDeclarationProductReceipt.pack.
