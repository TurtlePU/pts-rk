(** At the actual retained source, charge the original raw substitution
    to its own digit, then use that same code, stamp and physical history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories
 ArithmeticTermTowerBounds ArithmeticCapturedApplicationOrigin ArithmeticFusedPathDeclarationHead ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedCapturedLive
 ArithmeticFusedSelectedLive ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQueryCall ArithmeticDevelopedProjectedHistory ArithmeticDomainSyntax.
Module ArithmeticDevelopedCapturedHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation srt:=(unary TSort). Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Ltac lift m H law:=let z:=fresh in pose proof(m _ H)as z;rewrite law in z;exact z.
Definition offer G mid v pass n k u T d len X:=forall J f y z L p l h,mv G J f->
 val J(src(moved f mid))(rn f n)(rn f k)(rn f u)(rn f T)y->
 derives J(active p(sh(dst(rn f v))(act f pass))(rn f d)(rn f n)y Zero)->
 derives J(stamp p(rn f d)(rn f n)y l Zero h)->
 derives J(trace(dst(rn f v))(act f pass)(rn f n)y(rn f len)z L)->derives J(rename_formula f X).
Theorem run G e mid len v pass F T A budget r p q root s D C t T0 c X (w:paid G e mid len v)(fund:derives G(ArithmeticSourceStageConstruction.funded e mid))
 (b:H.basis G(at_model mid)F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))(tables:derives G(ready(dst v)pass))
 (typed:derives G(ty(at_model mid)(Succ(s 0))(s 1)t T0))(formed:derives G(ty(target F T A)(Succ(s 0))(s 1)T0(srt c)))(go:offer G mid v pass(s 0)(s 2)(s 3)T0(r 8)len X):derives G X.
Proof.
 pose(size:=ArithmeticDevelopedProjectedHistory.source_size G e mid fund).
 pose(n0:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[Succ(s 0);s 1;t;T0]0 typed).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ n0)(and_right _ _ _ size)).
 eapply(ArithmeticDevelopedCapturedLive.at_budget G(at_model mid)F T A budget v r p q root s D C t T0 c(r 8)(src mid)(sh(dst v)pass)X b root_n size typed formed(reflexive _ _)
 (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)).
 intros J f y chart l h m raw live mark. rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
 pose proof(m _ tables)as ready0;rewrite ArithmeticParallelPassBounds.ready_rename in ready0;unfold dst in ready0;rewrite ArithmeticTermTowerBounds.iterate_rename in ready0.
 eapply(ArithmeticDevelopedProjectedHistory.walk J _ (moved f mid)(rn f len)(rn f v)(act f pass)(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f T0)y _ win ready0
 ltac:(pose proof(m _ nn)as bound;cbn [rename_formula]in bound;rewrite ArithmeticProjectedNormalSweeps.source_ren in bound;exact bound)raw).
 intros K g z L more tr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun j=>g(f j)). pose(both:=join _ _ _ _ _ m more).
 pose(raw1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ K g more raw).
 pose proof(more _ live)as active0;rewrite ArithmeticFusedSelectedQueryStart.active_ren in active0.
 pose proof(more _ mark)as mark0;rewrite ArithmeticFusedSelectedLive.exact_stamp_ren in mark0.
 unfold src in raw1|-*;cbn [digit moved]in raw1;rewrite ArithmeticTermTowerBounds.iterate_rename in raw1;repeat rewrite rename_term_comp in raw1.
 repeat rewrite rename_term_comp in mark0;repeat rewrite rename_term_comp in active0.
 eapply(go K fg(rn g y)z L _ _ _ both raw1);[|exact mark0|].
 - erewrite <- ArithmeticFusedSelectedQueryCall.active_control;[exact active0|intro j].
   change (rn g(rn f(sh(dst v)pass j)) = sh(dst(rn fg v))(act fg pass)j);rewrite rename_term_comp,ArithmeticCapturedApplicationOrigin.shared_at;unfold dst;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity.
 - unfold trace,dst,act in tr|-*;rewrite ArithmeticTermTowerBounds.iterate_rename in tr;repeat rewrite rename_term_comp in tr;exact tr.
Qed.
End ArithmeticDevelopedCapturedHistory.
Print Assumptions ArithmeticDevelopedCapturedHistory.run.
