(** Product queries from original recursively typed marks. The finite
    table serves the actual normal operand before the substitution, as
    well as a typed operand whose declared classifier is itself a product. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticOffsetContextData ArithmeticTypedVariable ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSelectedQuery
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedTypedMark ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedTypedMarkQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Definition key (s:fs):=code Zero(s 0)(s 2)(s 3)(s 7)(s 9).
Definition matrix X Z k (s:fs):=And(Eq k(key s))(And(row X Z(s 0)(s 1)(s 2)(pi(s 4)(s 5))(s 3))
 (grades(obs X)(s 0)(s 1)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9))).
Lemma matrix_ren X Z k s f:rename_formula f(matrix X Z k s)=matrix(ren f X)(rn f Z)(rn f k)(rr f s).
Proof. unfold matrix,key;cbn [rename_formula];rewrite ArithmeticFusedSelectedQueryTable.code_ren,ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.
Lemma matrix_sub X Z k s f:subst_formula f(matrix X Z k s)=matrix(sub f X)(st f Z)(st f k)(ss f s).
Proof. unfold matrix,key,code,grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn [subst_formula];
 rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticFusedSelectedTypedMark.row_sub,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst,!ArithmeticOffsetContextData.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma matrix_ext X Z k s t(E:forall j,j<10->s j=t j):matrix X Z k s=matrix X Z k t.
Proof. unfold matrix,key;repeat rewrite E by lia;reflexivity. Qed.
Lemma matrix_bounded X Z k s:bounded(matrix X Z k s).
Proof. unfold matrix,grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first[apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition value X Z k:=exists_block 10(width X)(matrix(lift 10 X)(up 10 Z)(up 10 k)Var).
Definition predicate X Z:=value(ren S X)(shift_term Z)(Var 0).
Definition book X Z w table:=ArithmeticFiniteSets.realizes(predicate X Z)table(Succ(cap X w)).
Lemma value_ren X Z k f:rename_formula f(value X Z k)=value(ren f X)(rn f Z)(rn f k).
Proof. unfold value;rewrite ArithmeticBoundedClauseSyntax.block_rename,matrix_ren,ren_lift,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply matrix_ext;
 intros i h;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h. Qed.
Lemma value_sub X Z k f:subst_formula f(value X Z k)=value(sub f X)(st f Z)(st f k).
Proof. unfold value;rewrite ArithmeticGroundHornSyntax.block_subst,matrix_sub,sub_lift,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply matrix_ext;
 intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h. Qed.
Lemma pred_ren X Z f:rename_formula(lift_rename f)(predicate X Z)=predicate(ren f X)(rn f Z).
Proof. unfold predicate;rewrite value_ren,ren_shift,ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma pred_inst X Z k:inst k(predicate X Z)=value X Z k.
Proof. unfold predicate,inst;rewrite value_sub,sub_shift,instantiate_shift_term;reflexivity. Qed.
Lemma book_ren X Z w T f:rename_formula f(book X Z w T)=book(ren f X)(rn f Z)(rr f w)(rn f T).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;cbn[rename_term];rewrite ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity. Qed.
Theorem fresh G X Z w:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ(cap X w)))(book(ren S X)(shift_term Z)(rr S w)(Var 0))).
Proof. pose proof(ArithmeticFiniteSets.separation G(predicate X Z)(Succ(cap X w))ltac:(apply exists_bounded,matrix_bounded))as table.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in table;rewrite pred_ren in table;change(shift_term(Succ(cap X w)))with(Succ(rn S(cap X w)))in table;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in table;exact table.
Qed.
Definition put G X Z k s (H:derives G(matrix X Z k s))(bound:forall j,j<10->derives G(Le(s j)(width X))):derives G(value X Z k).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 10(width X)_ s bound);rewrite matrix_sub,assign_lift,!ArithmeticLocalAssignments.assign_up;erewrite matrix_ext;[exact H|intros j b;apply ArithmeticLocalAssignments.assign_before;exact b]. Qed.
Definition open_value G X Z k result(H:derives G(value X Z k))
 (go:forall J f s,mv G J f->derives J(matrix(ren f X)(rn f Z)(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun j=>10+j)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticFusedSelectedTypedMarkQuery.
Print Assumptions ArithmeticFusedSelectedTypedMarkQuery.fresh.
