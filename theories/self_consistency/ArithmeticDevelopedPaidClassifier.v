(** Initialize the physical classifier in a separate, fixed occurrence
    observer. The raw substitution is built at the caller's syntax bound.
    Its literal mark survives even when the chosen input is functional. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories ArithmeticTypedSourceTransfer
 ArithmeticDevelopedIndexedClassifier ArithmeticDevelopedIndexedLive ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedLive ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax.
Module ArithmeticDevelopedPaidClassifier.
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
Definition offer G q v n k u T d Z:=forall J f y p l h,mv G J f->val J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)y->
 derives J(active p(act f q)(rn f d)(rn f n)y Zero)->derives J(stamp p(rn f d)(rn f n)y l Zero h)->derives J(rename_formula f Z).
Definition carry G q v n k u T d Z J f (m:mv G J f)(go:offer G q v n k u T d Z):
 offer J(act f q)(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)(rn f d)(rename_formula f Z).
Proof. intros K g y p l h more raw live mark;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw;repeat rewrite rename_term_comp in live;repeat rewrite rename_term_comp in mark.
 eapply(go K _ y p l h(join _ _ _ _ _ m more)raw);[|exact mark].
 erewrite ArithmeticFusedSelectedQueryCall.active_control;[exact live|intro j;symmetry;apply rename_term_comp].
Qed.
Definition marked G X n k C D u T l h a z i d v q Z (M:derives G(ready X))(body:derives G(payload X(Succ n)C T Zero l h))
 (dec:derives G(sel(obs X)(selections X)(Succ n)k T l i))(arg:derives G(payload X n D u i a z))(nt:derives G(nf(obs X)(Succ n)T))(nu:derives G(nf(obs X)n u))
 (cut:derives G(Le k n))(credit:derives G(Le i d))(bn:derives G(Le n v))(bu:derives G(Le u v))(bt:derives G(Le T v))(pass:derives G(fr q))(go:offer G q v n k u T d Z):derives G Z.
Proof.
 pose(P:=obs X). pose(ok:=ArithmeticTypedSourceTransfer.joint _ _ (and_left _ _ _ M)).
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P P n u T Z ok ok nt nu);intros J f m su st.
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)_ su st(m _ cut)(m _ bn)(m _ bu)(m _ bt)).
 intros K g y more raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(mg:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)). pose(Y:=ren fg X).
 pose(scope:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more su);repeat rewrite rename_term_comp in scope.
 pose proof(mg _ dec)as chosen;unfold sel in chosen;rewrite ArithmeticSelectedStampProgram.selected_rename in chosen.
 pose(again:=carry _ _ _ _ _ _ _ _ _ _ _ mg go).
 eapply(ArithmeticDevelopedIndexedLive.at_marks K Y Y(rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg u)(rn fg T)(rn fg l)(rn fg h)(rn fg a)(rn fg z)
 (rn fg i)(rn fg d)y _ _ (act fg q)_ ltac:(lift mg M ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift mg M ArithmeticSelectedStampLeaves.ready_ren)
 ltac:(lift mg body ArithmeticSelectedStampWitness.payload_ren)chosen ltac:(lift mg arg ArithmeticSelectedStampWitness.payload_ren)(mg _ credit)scope
 (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw)(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw)
 ltac:(lift mg pass ArithmeticParallelPassObservation.frame_rename)).
 intros L z0 p mark flag mz live literal.
 exact(again L z0(rn z0 y)p mark flag mz(ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ _ _ mz raw)live literal).
Qed.
Theorem at_track G X S n k C D T c u V b i d v q Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(track:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))(cut:derives G(Le k n))(credit:derives G(Le i d))
 (bn:derives G(Le n v))(bu:derives G(Le u v))(bt:derives G(Le T v))(pass:derives G(fr q))(go:offer G q v n k u T d Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedIndexedClassifier.choose G X S n k C D T c u V b i Z M F N T0 track U typed UV cut).
 intros J f l h a z m body dec arg. pose(Y:=ren f X).
 eapply(marked J Y(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f T)l h a z(rn f i)(rn f d)(rn f v)(act f q)_
 ltac:(lift m M ArithmeticSelectedStampLeaves.ready_ren)body dec arg ltac:(lift m N ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift m U ArithmeticHereditaryNormalSyntax.normal_rename)(m _ cut)(m _ credit)(m _ bn)(m _ bu)(m _ bt)ltac:(lift m pass ArithmeticParallelPassObservation.frame_rename)
 (carry _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticDevelopedPaidClassifier.
Print Assumptions ArithmeticDevelopedPaidClassifier.at_track.
