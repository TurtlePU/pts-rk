(** Run the paid projected passes on the exact already-stamped raw term.
    The starting code is charged to the original digit. Its physical
    endpoint and its readback bill are charged to the selected later digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticSourceWindowBudget ArithmeticParallelRoundResources ArithmeticSourceLocations
 ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedInputPrice
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticNeutralTraceReadback ArithmeticNeutralSquarePrice ArithmeticConstructedStandardReadbackSyntax
 ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticDevelopedProjectedHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value. Local Abbreviation begin_at:=ArithmeticProjectedSweepWindow.start_at.
Local Abbreviation end_at:=ArithmeticProjectedSweepWindow.end_at. Local Abbreviation it:=iterate. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation cost:=ArithmeticNeutralTraceReadback.budget. 
Definition source_size G e mid (fund:derives G(ArithmeticSourceStageConstruction.funded e mid)):
 derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds(at_model mid)(src mid)).
Proof. apply ArithmeticSourceModelWitnesses.carriers;do 2 eapply and_right;exact fund. Qed.
Definition window_bound G e mid len v (w:paid G e mid len v):derives G(Le(start mid)(dst v)).
Proof.
 destruct w as [tower upper first final rounds small].
 eapply(ArithmeticSourceWindowBudget.repeated 0 G (e 3)(e 4)(e 5)(e 6)(begin_at mid)(end_at mid len));[exact tower| |exact upper|exact first|exact final].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact rounds].
Qed.
Local Opaque iterate.
Definition raw_bound G mid n k u t y (nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y):derives G(Le(Add n y)(start mid)).
Proof.
 eapply transitive;[eapply(sum_bound G n y(it 153(src mid)));[eapply transitive;[exact nn|apply increasing]|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ value)]|].
 unfold start,src;rewrite <-!iterate_add;apply height_monotone;lia.
Qed.
Theorem walk G e mid len v p n k u t y X (w:paid G e mid len v)(tables:derives G(ready(dst v)p))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y)
 (go:forall J f z H,mv G J f->derives J(trace(rn f(dst v))(act f p)(rn f n)(rn f y)(rn f len)z H)->derives J(rename_formula f X)):derives G X.
Proof.
 destruct w as [tower upper first final rounds small].
 eapply(ArithmeticProjectedSweepTerms.within G(e 4)(e 3)(e 5)(e 6)p(begin_at mid)(start mid)n y len(end_at mid len)(dst v)X tables tower first final rounds upper
 (raw_bound _ _ _ _ _ _ _ nn value)(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ value)go).
Qed.
Definition price_fields G v p n y len z H (tr:derives G(trace(dst v)p n y len z H)):derives G(ArithmeticNeutralTraceReadback.fields(shr(dst v)p)len v).
Proof.
 assert(run:derives G(Le(ArithmeticParallelPassBounds.runs(dst v))(it 650 v))).
 { eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|unfold dst;rewrite <-iterate_add;apply height_monotone;lia]. }
 apply and_intro;[exact run|apply and_intro;[|apply and_intro]].
 - eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|unfold dst;rewrite <-iterate_add;apply height_monotone;lia].
 - eapply transitive;[apply ArithmeticTypedSourceGreedyReplay.forms_price|unfold dst;rewrite <-iterate_add;apply height_monotone;lia].
 - eapply transitive;[exact(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _(and_left _ _ _ tr))|exact run].
Qed.
Theorem read G e mid len v p K n k u t y z H (w:paid G e mid len v)(tables:derives G(ready(dst v)p))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y)
 (tr:derives G(trace(dst v)p n y len z H))(mk:derives G(conditions K))(norm:derives G(nf K n z)):
 derives G(let b:=cost(shr(dst v)p)n z len v in And(pkg b n y z)(pay b(it 1100 v))).
Proof.
 pose(s:=transitive _ _ _ _ (raw_bound _ _ _ _ _ _ _ nn value)(window_bound _ _ _ _ _ w)).
 pose(nt:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n y)s).
 pose(yt:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n y)s).
 pose(zt:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n z)(and_right _ _ _ tr)).
 apply and_intro.
 - eapply ArithmeticNeutralTraceReadback.read;[exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)|exact mk|exact norm|exact(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ value)| | | |].
   + eapply transitive;[exact nt|unfold dst;apply height_monotone;lia].
   + eapply transitive;[exact yt|unfold dst;apply height_monotone;lia].
   + eapply transitive;[exact yt|apply ArithmeticParallelRoundResources.global_bound].
   + exact(ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _(and_left _ _ _ tr)).
 - eapply ArithmeticNeutralTraceReadback.price;[eapply transitive;[exact nt|unfold dst;apply height_monotone;lia]|eapply transitive;[exact zt|unfold dst;apply height_monotone;lia]|exact(price_fields _ _ _ _ _ _ _ _ tr)].
Qed.
End ArithmeticDevelopedProjectedHistory.
Print Assumptions ArithmeticDevelopedProjectedHistory.walk.
Print Assumptions ArithmeticDevelopedProjectedHistory.read.
