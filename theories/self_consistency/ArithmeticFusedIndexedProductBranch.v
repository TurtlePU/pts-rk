(** Discharge the actual Product branch of the framed normalized typing
    induction. Its domain, readback and codomain are the three unaltered
    recursive premises in the shorter original table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticTypedEnvironmentSyntax ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch
 ArithmeticFusedSourceRange ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedSetup
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralClauses ArithmeticFusedIndexedProductClause.
Module ArithmeticFusedIndexedProductBranch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module P:=ArithmeticFusedFramedRowsFamily.ArithmeticFusedFramedRowsFamily.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Module T:=R.B.T. Module RR:=R.R.
Local Abbreviation schema:=P.schema. Local Abbreviation rn:=rename_term.
Local Abbreviation lc:=12. Local Abbreviation lift:=(fun i:nat=>12+i).
Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fields:=ArithmeticFusedZeroStructuralClauses.product_fields.
Local Abbreviation info PF F0 p e d:=(P.Family (RR.F.origin PF) (F0,p) e d).
Definition branch G PF F0 p M cash j T0 L x e d (O:=RR.F.origin PF)
 (r:D0.ready G PF (F0,p)) (setup:U.ready G F0 p) (ih:derives G (RR.S.rows P.observation false PF (F0,p) M cash j))
 (state:derives G (T.state O j T0 L)) (bt:derives G (Le T0 (T.pool_limit O))) (bl:derives G (Le L (T.pool_limit O)))
 (space:derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) cash)) (depth:derives G (Le (Add d (Succ j)) (T.carrier O)))
 (actual:derives G (ArithmeticTypedFamilyClosure.actual schema (info PF F0 p e d) x)):
 ArithmeticRelativeHornCases.branch typing_product G (normal_bound O) (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x
 (inst x (RR.I.property schema (info PF F0 p e d))).
Proof.
 pose (z:=lift). pose (PF':=RR.F.ren z PF). pose (F':=R.F.rename_family z F0). pose (p':=RR.map (rn z) p).
 pose proof (ArithmeticTypedFamilyClosure.head schema G (info PF F0 p e d) L x typing_product actual) as pt.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticClauseRenaming.renamed_instance,RR.I.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite RR.I.property_inst.
 match goal with |- derives ?G1 _=>change (derives G1 (RR.I.at_code schema (P.Family (RR.F.origin PF') (F',p') (rn z e) (rn z d))
  (query Typing [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)]))) end.
 eapply RR.I.introduce. match goal with |- derives (?A::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 12 (normal_bound O) G A);
 pose proof (here J A) as matrix end.
 pose proof (mv _ ih) as ih';rewrite ArithmeticFusedStagedDispatch.Source.rows_ren in ih'.
 pose proof (mv _ state) as st;rewrite T.state_ren in st.
 eapply (ArithmeticFusedIndexedProductClause.source _ PF' F' p' (rn z M) (rn z cash) (rn z j) (rn z T0) (rn z L)
 (rn z e) (rn z d) fields (Var 4) (Var 5));
 [exact (D0.carry _ _ z PF (F0,p) mv r)|exact (U.carry _ _ z F0 p mv setup)|exact ih'|exact st|exact (mv _ bt)|exact (mv _ bl)|
 exact (mv _ space)|exact (mv _ depth)|exact pt| | | | | | |].
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 0
   (slot Typing) [Var 0;Var 1;Var 2;sort (Var 6)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 1
   (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 2
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 3;sort (Var 8)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 0 Natural
   [Var 6;Var 7] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 1 Natural
   [Var 8;Var 9] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 2 Natural
   [Var 10;Var 11] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table O) (Succ (syntax_bound O)) L (T.carrier O) x 3 Maximum
   [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl matrix).
Defined.
End ArithmeticFusedIndexedProductBranch.
Print Assumptions ArithmeticFusedIndexedProductBranch.branch.
