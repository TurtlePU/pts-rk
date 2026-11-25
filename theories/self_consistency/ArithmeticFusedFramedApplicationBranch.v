(** Read the original application matrix, including both ReadN rows and its dependent substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticTypedEnvironmentSyntax ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch
 ArithmeticFusedSourceRange ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedSetup
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralClauses ArithmeticFusedFramedApplicationClause ArithmeticFusedFramedApplicationInputs ArithmeticTypingRowDescent.
Module ArithmeticFusedFramedApplicationBranch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation schema:=ArithmeticFusedFramedRowsFamily.schema. Local Abbreviation rn:=rename_term.
Local Abbreviation lift:=(fun i:nat=>15+i).
Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fields:=ArithmeticFusedZeroStructuralClauses.application_fields.
Local Abbreviation info PF F0 p e d:=(ArithmeticFusedFramedRowsFamily.Family (ArithmeticFusedFramedRows.R.F.origin PF) (F0,p) e d).
Definition branch G PF F0 p M cash j T0 L x e d (O:=ArithmeticFusedFramedRows.R.F.origin PF)
 (solve:forall J z,ArithmeticFusedZeroFrameWitnesses.move G J z->forall f,
    ArithmeticFusedFramedApplicationInputs.inputs J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p) f (rn z e) (rn z d)->
    derives J (ArithmeticFusedFramedRows.spec (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p) (f 0) (f 1) (rn z e) (rn z d) (app (f 4) (f 5)) (f 6)))
 (r:ArithmeticFusedFramedRowsDispatch.ready G PF (F0,p)) (setup:ArithmeticFusedFramedSetup.ready G F0 p) (ih:derives G (ArithmeticFusedFramedRows.R.S.rows ArithmeticFusedFramedRowsFamily.observation false PF (F0,p) M cash j))
 (state:derives G (ArithmeticTypingRowDescent.state O j T0 L)) (bt:derives G (Le T0 (ArithmeticTypingRowDescent.pool_limit O))) (bl:derives G (Le L (ArithmeticTypingRowDescent.pool_limit O)))
 (space:derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) cash)) (depth:derives G (Le (Add d (Succ j)) (ArithmeticTypingRowDescent.carrier O)))
 (actual:derives G (ArithmeticTypedFamilyClosure.actual schema (info PF F0 p e d) x)):
 ArithmeticRelativeHornCases.branch typing_application G (normal_bound O) (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x
 (inst x (ArithmeticFusedFramedRows.R.I.property schema (info PF F0 p e d))).
Proof.
 pose (z:=lift). pose (PF':=ArithmeticFusedFramedRows.R.F.ren z PF). pose (F':=ArithmeticFusedFramedRows.F.rename_family z F0). pose (p':=ArithmeticFusedFramedRows.R.map (rn z) p).
 pose proof (ArithmeticTypedFamilyClosure.head schema G (info PF F0 p e d) L x typing_application actual) as pt.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticClauseRenaming.renamed_instance,ArithmeticFusedFramedRows.R.I.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite ArithmeticFusedFramedRows.R.I.property_inst.
 match goal with |- derives ?G1 _=>change (derives G1 (ArithmeticFusedFramedRows.R.I.at_code schema (ArithmeticFusedFramedRowsFamily.Family (ArithmeticFusedFramedRows.R.F.origin PF') (F',p') (rn z e) (rn z d))
  (query Typing [Var 0;Var 1;app (Var 2) (Var 3);Var 6]))) end.
 eapply ArithmeticFusedFramedRows.R.I.introduce. match goal with |- derives (?A::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 15 (normal_bound O) G A);
 pose proof (here J A) as matrix end.
 pose proof (mv _ ih) as ih';rewrite ArithmeticFusedStagedDispatch.Source.rows_ren in ih'.
 pose proof (mv _ state) as st;rewrite ArithmeticTypingRowDescent.state_ren in st.

 eapply (solve _ z mv fields).
 eapply (ArithmeticFusedFramedApplicationClause.source _ PF' F' p' (rn z M) (rn z cash) (rn z j) (rn z T0) (rn z L)
 (rn z e) (rn z d) fields);[exact (ArithmeticFusedFramedRowsDispatch.carry _ _ z PF (F0,p) mv r)|exact (ArithmeticFusedFramedSetup.carry _ _ z F0 p mv setup)|exact ih'|exact st|
 exact (mv _ bt)|exact (mv _ bl)|exact (mv _ space)|exact (mv _ depth)|exact pt|..].
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 0
   (slot Typing) [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 1
   (slot Typing) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 3
   (slot Typing) [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 4
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 11)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 5
   (slot Typing) [Var 0;Var 1;Var 6;sort (Var 11)] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 6
   (slot Normal) [Var 0;Var 6] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 7
   (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 8
   (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 0
   Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 1
   Natural [Var 11;Var 12] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table O) (Succ (syntax_bound O)) L (ArithmeticTypingRowDescent.carrier O) x 2
   Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl matrix).
Defined.
End ArithmeticFusedFramedApplicationBranch.
Print Assumptions ArithmeticFusedFramedApplicationBranch.branch.
