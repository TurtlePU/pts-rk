(** Activate the actual captured copy using one signed operand whose
    domain and body prices remain observable on its chosen mark. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticTypingShiftSetup
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedPathDeclarationExactLambda ArithmeticRankStampChildren ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticRankedLookupInterfaces ArithmeticMaximumFunctionality ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison ArithmeticSourceBinderOffsets ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticTermTowerBounds ArithmeticParallelPassObservation ArithmeticDevelopedIndexedLive ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationLambdaSeed ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticDomainSyntax.
Module ArithmeticFusedPathDeclarationSignedStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module L:=ArithmeticFusedPathDeclarationExactLambda.ArithmeticFusedPathDeclarationExactLambda.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation frame S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)).
Local Abbreviation tracks:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation ranks0:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation origin:=ArithmeticDevelopedIndexedLive.origin.
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition classifier G X S n k C T c i a result (mx:derives G(ready X))(fs:derives G(frame S X))
 (normal:derives G(nf(obs X)(Succ n)T))(typ:derives G(ty(obs X)(Succ n)C T(srt c)))(tr:derives G(tracks(prefixes X)(Succ n)C k i))
 (value:derives G(num(obs X)a i))(cut:derives G(Le k n))
 (go:forall J f Z l h,mv G J f->derives J(graph(ren f X)Z)->
 derives J(signed(ren f X)Z(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero l h)->
 derives J(sel(obs(ren f X))(selections(ren f X))(Succ(rn f n))(rn f k)(rn f T)l(rn f i))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticFusedSelectedTypedMarkTable.fresh G X)|].
 match goal with |-derives (?Z::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G Z);pose(J:=Z::K);pose(chart:=and_right _ _ _ (here K Z))end.
 pose(f:=Datatypes.S). pose(Y:=ren f X). pose(S0:=ArithmeticTypingShiftSetup.rename_parameters f S).
 pose proof(m _ typ)as tm;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tm.
 pose(out:=L.top J Y S0(Var 0)(Succ(rn f n))(rn f C)(rn f T)(rn f c)ltac:(take m mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(take m fs ArithmeticSelectedDeclarationHead.inputs_ren)chart
 ltac:(take m normal ArithmeticHereditaryNormalSyntax.normal_rename)tm).
 pose(width:=(fst(ArithmeticRankStampChildren.top_input G(obs X)(Succ n)C T c normal typ))0 ltac:(lia)).
 pose(bound:=successor_right _ _ _ cut). pose(limit:=transitive _ _ _ _ bound width). pose(credit:=ArithmeticRankStampChildren.num_width _ _ _ _ 1 value).
 eapply ArithmeticFusedSelectedTypedMarkWitness.open_row;[exact out|];intros K g l h later row;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(joined:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m later). pose(fg:=fun z=>g(f z)).
 change(derives K(signed(ren g Y)(rn g(Var 0))(Succ(rn g(rn f n)))(rn g(rn f C))(rn g(rn f T))(rn g(srt(rn f c)))Zero l h))in row.
 unfold Y in row;rewrite ren_comp,ArithmeticArgumentPruning.unary_rename in row;repeat rewrite rename_term_comp in row.
 eapply(go K fg(rn g(Var 0))l h joined);[|exact row|].
 - pose proof(later (graph Y(Var 0))chart)as tb;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tb;unfold Y in tb;rewrite ren_comp in tb;exact tb.
 - eapply ArithmeticSelectedStampWitness.choose;[do 2 eapply and_right;eapply and_left;exact row|exact(joined _ limit)|exact(joined _ credit)|exact(joined _ bound)|].
   pose proof(joined _ tr)as t0;rewrite ArithmeticSelectedDeclarations.tracks_ren in t0;exact t0.
Qed.
Definition sources G X v n k C D T c u V i d q y A (raw:val G v n k u T y) Z:=
 forall J f chart l h B ca av cb bv mark (m:mv G J f)(Y:=ren f X)(r:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw),
 derives J(graph Y chart)->derives J(signed Y chart(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero l h)->
 derives J(sel(obs Y)(selections Y)(Succ(rn f n))(rn f k)(rn f T)l(rn f i))->derives J(Eq(rn f V)(pi(rn f A)B))->
 derives J(ranks0(obs Y)(rn f n)(rn f D)(rn f A)B ca av cb bv)->derives J(view(Succ av)bv(rn f i))->
 derives J(signed Y chart(rn f n)(rn f D)(rn f u)(rn f V)(rn f i)mark(Succ Zero))->
 derives J(reading(src Y)(rn f n)(rn f u)mark av bv)->
 origin J Y Y(rn f n)(rn f k)(rn f u)(rn f T)l h mark(Succ Zero)(rn f i)(rn f d)(rn f y)
 (ArithmeticTermTowerBounds.iterate 153(rn f v))(ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ r)(act f q)(rename_formula f Z).
Theorem at_value G X S n k C D T c u V a i d v q y A t Z (mx:derives G(ready X))(fs:derives G(frame S X))
 (normal:derives G(nf(obs X)(Succ n)T))(typ:derives G(ty(obs X)(Succ n)C T(srt c)))(tr:derives G(tracks(prefixes X)(Succ n)C k i))
 (data:derives G(actual(obs X)n D u V a i))(lambda:derives G(Eq u(lam A t)))(cut:derives G(Le k n))(credit:derives G(Le i d))
 (su:sc G n u)(raw:val G v n k u T y)(pass:derives G(fr q))(go:sources G X v n k C D T c u V i d q y A raw Z):derives G Z.
Proof.
 pose(value:=and_right _ _ _ (and_right _ _ _ data)).
 eapply(classifier _ _ _ _ _ _ _ _ _ _ _ mx fs normal typ tr value cut);intros J f chart l h m table body decl.
 pose proof(m _ lambda)as lm;cbn[rename_formula]in lm;rewrite ArithmeticBinaryConstructors.binary_rename in lm.
 eapply(L.at_lambda J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S)chart(rn f n)(rn f D)(rn f u)(rn f V)(rn f A)(rn f t)(rn f a)(rn f i)_
 ltac:(take m mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(take m fs ArithmeticSelectedDeclarationHead.inputs_ren)table ltac:(take m data ArithmeticSourceBinderOffsets.input_ren)lm).
 intros K g B ca av cb bv mark more eq prices max0 signed0 reading0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(mg:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more);pose(fg:=fun z=>g(f z));pose(Y:=ren fg X).
 rewrite ren_comp in prices,signed0,reading0;repeat rewrite rename_term_comp in prices;repeat rewrite rename_term_comp in signed0;repeat rewrite rename_term_comp in reading0;repeat rewrite rename_term_comp in eq;repeat rewrite rename_term_comp in max0.
 pose proof(more _ table)as chart0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren,ren_comp in chart0.
 pose proof(more _ body)as body0;rewrite ArithmeticFusedSelectedTypedMarkWitness.signed_ren,ren_comp,ArithmeticArgumentPruning.unary_rename in body0;cbn[rename_term]in body0;repeat rewrite rename_term_comp in body0.
 assert(decl0:derives K(sel(obs(ren g(ren f X)))(selections(ren g(ren f X)))(Succ(rn g(rn f n)))(rn g(rn f k))(rn g(rn f T))(rn g l)(rn g(rn f i)))).
 {pose proof(more _ decl)as d0;unfold sel in d0;rewrite ArithmeticSelectedStampProgram.selected_rename in d0;exact d0. }
 rewrite ren_comp in decl0;repeat rewrite rename_term_comp in decl0.
 pose(r:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ K fg mg raw).
 pose(scope0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg su). pose(sy:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ r).
 pose(source:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ r). pose(op:=ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ r).
 eapply(ArithmeticDevelopedIndexedLive.observed K Y Y(rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg u)(rn fg T)(rn g l)(rn g h)mark(Succ Zero)(rn fg i)(rn fg d)(rn fg y)_ _(act fg q)_
 ltac:(take mg mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(take mg mx ArithmeticSelectedStampLeaves.ready_ren)(and_left _ _ _ body0)decl0(and_left _ _ _ signed0)(mg _ credit)scope0 sy source op ltac:(take mg pass ArithmeticParallelPassObservation.frame_rename)).
 exact(go K fg(rn g chart)(rn g l)(rn g h)B ca av cb bv mark mg chart0 body0 decl0 eq prices max0 signed0 reading0).
Qed.
End ArithmeticFusedPathDeclarationSignedStart.
Print Assumptions ArithmeticFusedPathDeclarationSignedStart.at_value.
