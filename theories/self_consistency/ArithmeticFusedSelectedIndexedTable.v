(** One finite chart of reached product-typed copies at every binder depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedFinite ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedTable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedQuery.ArithmeticFusedSelectedIndexedQuery.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation liftp:=ArithmeticOffsetSubstitutionSetup.up_parameters. Local Abbreviation truth:=ArithmeticFiniteSets.realizes.
Definition schema:=ArithmeticFusedSelectedIndexedFinite.Schema 18 matrix matrix_ext matrix_ren matrix_sub matrix_bounded.
Definition value:=ArithmeticFusedSelectedIndexedFinite.value schema.
Definition predicate:=ArithmeticFusedSelectedIndexedFinite.predicate schema.
Definition book:=ArithmeticFusedSelectedIndexedFinite.book schema.
Definition value_ext:=ArithmeticFusedSelectedIndexedFinite.value_ext schema.
Definition value_ren:=ArithmeticFusedSelectedIndexedFinite.value_ren schema.
Definition value_sub:=ArithmeticFusedSelectedIndexedFinite.value_sub schema.
Definition pred_ren:=ArithmeticFusedSelectedIndexedFinite.pred_ren schema.
Definition pred_inst:=ArithmeticFusedSelectedIndexedFinite.pred_inst schema.
Definition book_ren:=ArithmeticFusedSelectedIndexedFinite.book_ren schema.
Definition fresh:=ArithmeticFusedSelectedIndexedFinite.fresh schema.
Definition put:=ArithmeticFusedSelectedIndexedFinite.put schema.
Definition read G X Z P w p n t l i j result (B:derives G(book X Z P w(p 29)))(L:p 30=cap X w)
 (K:derives G(ArithmeticFusedSelectedQuery.cell p Zero n t l i j))
 (go:forall J f s,mv G J f->derives J(matrix(ren f X)(rn f Z)(rp f P)(rr f w)(ArithmeticFusedSelectedQuery.code Zero(rn f n)(rn f t)(rn f l)(rn f i)(rn f j))s)->derives J(rename_formula f result)):derives G result.
Proof. assert(T:derives G(truth(predicate X Z P w)(p 29)(Succ(p 30))))by(rewrite L;exact B).
 pose proof(ArithmeticFusedSelectedQuery.read G p _ Zero n t l i j T K)as V;rewrite pred_inst in V.
 eapply eliminate;[|exact V];unfold raise;pose(f:=fun h=>18+h);eapply(go _ f Var);[apply ArithmeticSourceModelWitnesses.under_block|].
 pose proof(ArithmeticFusedSelectedQueryTable.code_ren Zero n t l i j f)as eq;cbn[rename_term]in eq;rewrite <-eq;apply here. Qed.
End ArithmeticFusedSelectedIndexedTable.
Print Assumptions ArithmeticFusedSelectedIndexedTable.fresh.
