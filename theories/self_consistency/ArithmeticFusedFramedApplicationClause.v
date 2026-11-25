(** Read the dependent application premises in the finite source table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFramedRows ArithmeticFusedFramedApplicationInputs ArithmeticFusedIndexedProductClause StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticHornProofs ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticPositiveMonotonicity
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure
 ArithmeticFusedFutureFrameFamily ArithmeticFusedStagedSource ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticFusedFramedPremise
 ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedZeroStructuralReadback ArithmeticFusedZeroStructuralClauses ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroTotality
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLeaves ArithmeticFusedIndexedProductSource.
Module ArithmeticFusedFramedApplicationClause.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation low O L op xs:=(fact L (ArithmeticTypingRowDescent.carrier O) (slot op) xs).
Definition source G PF F0 p M cash j T0 L e d (f:nat->term)
 (O:=ArithmeticFusedFramedRows.R.F.origin PF) (k:=f 0) (C:=f 1) (A:=f 2) (B:=f 3)
 (r:ArithmeticFusedFramedRowsDispatch.ready G PF (F0,p)) (s:ArithmeticFusedFramedSetup.ready G F0 p)
 (ih:derives G (ArithmeticFusedFramedRows.R.S.rows ArithmeticFusedFramedRowsFamily.observation false PF (F0,p) M cash j))
 (st:derives G (ArithmeticTypingRowDescent.state O j T0 L))
 (bt:derives G (Le T0 (ArithmeticTypingRowDescent.pool_limit O))) (bl:derives G (Le L (ArithmeticTypingRowDescent.pool_limit O)))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) cash))
 (grade:derives G (Le (Add d (Succ j)) (ArithmeticTypingRowDescent.carrier O)))
 (parent:derives G (typ O k C (app (f 4) (f 5)) (f 6)))
 (hr:derives G (low O L Typing [k;C;f 4;pi A B])) (ar:derives G (low O L Typing [k;C;f 5;A]))
 (dr:derives G (low O L Typing [k;C;A;sort (f 7)]))
 (cr:derives G (low O L Typing [Succ k;ext C A;B;sort (f 9)]))
 (tr:derives G (low O L Typing [k;C;f 6;sort (f 9)]))
 (tn:derives G (low O L Normal [k;f 6]))
 (ra:derives G (low O L ReadN [k;f 5;f 14;f 13])) (rt:derives G (low O L ReadN [k;f 15;f 16;f 6]))
 (ga:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Natural [f 7;f 8]))
 (gb:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Natural [f 9;f 10]))
 (sub:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Substitute [Zero;f 13;B;f 15])):
 ArithmeticFusedFramedApplicationInputs.inputs G PF F0 p f e d.
Proof.
 pose (orig:=ArithmeticFusedIndexedProductClause.original G O j T0 L).
 pose (model:=ArithmeticFusedFramedRowsDispatch.orig _ _ _ r).
 pose (fixed:=ArithmeticFusedFramedRowsDispatch.source _ _ _ r).
 pose proof (orig Typing _ model st hr) as ht. pose proof (orig Typing _ model st ar) as atype.
 pose proof (orig Typing _ model st dr) as dt. pose proof (orig Typing _ model st cr) as ct.
 pose proof (orig Typing _ model st tr) as tt0. pose proof (orig Normal _ model st tn) as norm.
 pose proof (orig ReadN _ model st ra) as rarg. pose proof (orig ReadN _ model st rt) as rterm.
 pose proof (ArithmeticFusedFramedRowsDispatch.origin_ok _ _ _ r) as eq.
 change (O=ArithmeticFusedFramedRows.F.origin F0) in eq.
 rewrite eq in parent,ht,atype,dt,ct,tt0,norm,rarg,rterm,ga,gb,sub.
 pose (gate:=ArithmeticFusedZeroTotality.gate G F0 fixed (ArithmeticFusedFramedSetup.provider s) (ArithmeticFusedFramedSetup.data_bound s)).
 pose (child:=ArithmeticFusedFramedPremise.child G PF (F0,p) M cash j T0 L e d ih st bt bl reach grade).
 refine (ArithmeticFusedFramedApplicationInputs.Inputs _ _ _ _ _ _ _ r s _ atype tt0
 (child false _ _ _ _ dr) (child true _ _ _ _ cr) (child false _ _ _ _ hr) (child false _ _ _ _ ar) (child false _ _ _ _ tr) _).
 - intro i;destruct i;cbn [ArithmeticFusedZeroStructuralReadback.raw ArithmeticFusedZeroStructuralInputs.input
     ArithmeticFusedZeroStructuralInputs.subject ArithmeticFusedZeroStructuralInputs.classifier ArithmeticFusedZeroStructuralReadback.output].
   all: first [exact parent|exact dt|exact ct|exact ht|exact ga|exact gb|exact rarg|exact rterm|exact sub|exact norm|apply eq_reflexivity|
    eapply (ArithmeticFusedZeroFrameInduction.at_typing G F0);[exact fixed|exact gate|first [exact dt|exact ct|exact ht|exact atype|exact tt0]]].
 - rewrite <-eq;exact (ArithmeticFusedFramedPremise.paid_binder G PF j d grade).
Defined.
End ArithmeticFusedFramedApplicationClause.
Print Assumptions ArithmeticFusedFramedApplicationClause.source.
