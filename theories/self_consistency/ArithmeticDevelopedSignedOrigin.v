(** Keep the original typed charts and the actual arbitrary-cutoff copy
    transaction together at one authenticated hidden classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories ArithmeticTypedSourceTransfer
 ArithmeticDevelopedIndexedClassifier ArithmeticDevelopedIndexedLive ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedLive ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTermTowerBounds ArithmeticFusedSelectedTypedMarkIndexed ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticDomainSyntax.
Module ArithmeticDevelopedSignedOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frm S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation origin:=ArithmeticDevelopedIndexedLive.origin.
Local Abbreviation scope:=ArithmeticProjectedRawInput.scoped.
Definition sources G X v n k C D T c u V i d q y (raw:val G v n k u T y) Z:=
 forall J f chart l h a z (m:mv G J f)(Y:=ren f X)(r:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw),
 derives J(graph Y chart)->derives J(signed Y chart(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero l h)->
 derives J(sel(obs Y)(selections Y)(Succ(rn f n))(rn f k)(rn f T)l(rn f i))->
 derives J(signed Y chart(rn f n)(rn f D)(rn f u)(rn f V)(rn f i)a z)->
 origin J Y Y(rn f n)(rn f k)(rn f u)(rn f T)l h a z(rn f i)(rn f d)(rn f y)
 (ArithmeticTermTowerBounds.iterate 153(rn f v))(ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ r)(act f q)(rename_formula f Z).
Theorem at_value G X S n k C D T c u V b i d v q y Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(track:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))(cut:derives G(Le k n))(credit:derives G(Le i d))
 (su:scope G n u)(raw:val G v n k u T y)(pass:derives G(fr q))(go:sources G X v n k C D T c u V i d q y raw Z):derives G Z.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkIndexed.choose G X S n k C D T c u V b i Z M F N T0 track U typed UV cut).
 intros J f chart l h a z m table body declaration operand.
 pose(Y:=ren f X). pose(r:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw).
 pose(scope0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su). pose(sy:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ r).
 pose(source:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ r). pose(op:=ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ r).
 eapply(ArithmeticDevelopedIndexedLive.observed J Y Y(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f T)l h a z(rn f i)(rn f d)(rn f y)_ _ (act f q)_ 
 ltac:(lift m M ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift m M ArithmeticSelectedStampLeaves.ready_ren)(and_left _ _ _ body)declaration(and_left _ _ _ operand)
 (m _ credit)scope0 sy source op ltac:(lift m pass ArithmeticParallelPassObservation.frame_rename)).
 exact(go J f chart l h a z m table body declaration operand).
Qed.
Definition offer G X v n k C D T c u V i d q Z:=forall J f y (m:mv G J f)(raw:val J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)y),
 sources J(ren f X)(rn f v)(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f u)(rn f V)(rn f i)(rn f d)(act f q)y raw(rename_formula f Z).
Theorem at_track G X S n k C D T c u V b i d v q Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(track:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))(cut:derives G(Le k n))(credit:derives G(Le i d))
 (bn:derives G(Le n v))(bu:derives G(Le u v))(bt:derives G(Le T v))(pass:derives G(fr q))(go:offer G X v n k C D T c u V i d q Z):derives G Z.
Proof.
 pose(P:=obs X). pose(ok:=ArithmeticTypedSourceTransfer.joint _ _ (and_left _ _ _ M)).
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P P n u T Z ok ok N U);intros J f m su st.
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)_ su st(m _ cut)(m _ bn)(m _ bu)(m _ bt)).
 intros K g y more raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(mg:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)). pose(Y:=ren fg X).
 pose(scope0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more su);repeat rewrite rename_term_comp in scope0.
 eapply(at_value K Y _ (rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg T)(rn fg c)(rn fg u)(rn fg V)(rn fg b)(rn fg i)(rn fg d)(rn fg v)(act fg q)y _
 ltac:(lift mg M ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift mg F ArithmeticSelectedDeclarationHead.inputs_ren)
 ltac:(lift mg N ArithmeticHereditaryNormalSyntax.normal_rename)).
 - pose proof(mg _ T0)as h0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in h0;exact h0.
 - lift mg track ArithmeticSelectedDeclarations.tracks_ren.
 - lift mg U ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift mg typed ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift mg UV ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - exact(mg _ cut).
 - exact(mg _ credit).
 - exact scope0.
 - lift mg pass ArithmeticParallelPassObservation.frame_rename.
 - exact(go K fg y mg raw).
Qed.
End ArithmeticDevelopedSignedOrigin.
Print Assumptions ArithmeticDevelopedSignedOrigin.at_track.
