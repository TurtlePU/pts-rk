(** The product branch of the original, shorter normalized typing matrix.
    Both remembered premises are selected from this very table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticHornProofs ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticPositiveMonotonicity
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure
 ArithmeticFusedFutureFrameFamily ArithmeticFusedStagedSource ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticFusedFramedPremise
 ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedZeroStructuralReadback ArithmeticFusedZeroStructuralClauses ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroTotality
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLeaves ArithmeticFusedIndexedProductSource.
Module ArithmeticFusedIndexedProductClause.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module P:=ArithmeticFusedFramedRowsFamily.ArithmeticFusedFramedRowsFamily.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Module A:=ArithmeticFusedIndexedProductSource.ArithmeticFusedIndexedProductSource.
Module T:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module RR:=R.R. Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation low O L op xs:=(fact L (T.carrier O) (slot op) xs).
Definition original G O j T0 L op xs (m:derives G (conditions O)) (state:derives G (T.state O j T0 L)) (line:derives G (low O L op xs)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table O) (T.carrier O) op xs).
Proof. apply and_intro;[exact (and_left _ _ _ line)|]. eapply ArithmeticPositiveMonotonicity.use_included;
 [exact (T.original_rows G O j T0 L m state)|exact (and_left _ _ _ line)|exact (and_right _ _ _ line)]. Defined.
Definition source G PF F0 p M0 cash j T0 L e d f ann cert
 (O:=RR.F.origin PF) (H:=F.origin F0) (k:=f 0) (C:=f 1) (A0:=f 2) (B0:=f 3) (a:=f 7) (i:=f 8) (b:=f 9) (b0:=f 10) (c:=f 11) (l:=f 12)
 (r:D0.ready G PF (F0,p)) (s:U.ready G F0 p) (ih:derives G (RR.S.rows P.observation false PF (F0,p) M0 cash j))
 (state:derives G (T.state O j T0 L)) (bt:derives G (Le T0 (T.pool_limit O))) (bl:derives G (Le L (T.pool_limit O)))
 (reach:derives G (Le (S0.reserve e M0 (Succ j)) cash)) (grade:derives G (Le (Add d (Succ j)) (T.carrier O)))
 (parent:derives G (typing O k C (pi A0 B0) (sort c))) (domain:derives G (low O L Typing [k;C;A0;sort a]))
 (read:derives G (low O L ReadN [k;A0;cert;ann])) (cod:derives G (low O L Typing [Succ k;ext C ann;B0;sort b]))
 (ga:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Natural [a;i])) (gb:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Natural [b;b0]))
 (gc:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Natural [c;l])) (mx:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Maximum [Succ i;b0;l])):
 derives G (R.spec F0 p k C e d (pi A0 B0) (sort c)).
Proof.
 pose proof (D0.source _ _ _ r) as fixed.
 pose proof (ArithmeticFusedFramedPremise.child G PF (F0,p) M0 cash j T0 L e d ih state bt bl reach grade false k C A0 (sort a) domain) as dr.
 pose proof (ArithmeticFusedFramedPremise.child G PF (F0,p) M0 cash j T0 L e d ih state bt bl reach grade true (Succ k) (ext C ann) B0 (sort b) cod) as cr.
 pose proof (original G O j T0 L Typing _ (D0.orig _ _ _ r) state domain) as dt.
 pose proof (original G O j T0 L Typing _ (D0.orig _ _ _ r) state cod) as ct.
 pose proof (original G O j T0 L ReadN _ (D0.orig _ _ _ r) state read) as rd.
 pose proof (ArithmeticFusedFramedPremise.paid_binder G PF j d grade) as dep.
 pose proof (D0.origin_ok _ _ _ r) as eq;change (O=H) in eq. fold O in dep. rewrite eq in parent,rd,dt,ct,ga,gb,gc,mx,dep.
 pose proof (ArithmeticFusedZeroTotality.gate G F0 fixed (U.provider s) (U.data_bound s)) as gate.
 eapply (A.spec G PF F0 p f e d ann cert);constructor;[exact r|exact s| |exact rd|exact dr|exact cr|exact dep].
 intro t;destruct t;cbn [ArithmeticFusedZeroStructuralReadback.raw I.input I.subject ArithmeticFusedZeroStructuralReadback.output I.classifier];first
 [exact parent|exact dt|exact ct|exact ga|exact gb|exact gc|exact mx|apply eq_reflexivity|
 eapply (ArithmeticFusedZeroFrameInduction.at_typing G F0);[exact fixed|exact gate|first [exact dt|exact ct]]].
Defined.
End ArithmeticFusedIndexedProductClause.
Print Assumptions ArithmeticFusedIndexedProductClause.source.
