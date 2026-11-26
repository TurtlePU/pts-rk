(** At an original application the hidden operator type is a literal
    product. Construct its complete projected history once, for both
    components, even when the operator and the substituted term are lambdas
    or applications in their respective original contexts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow
 ArithmeticParallelPassBounds ArithmeticProjectedSweepTerms ArithmeticProjectedNormalSweeps ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedCapturedHistory
 ArithmeticDevelopedClassifiedProduct ArithmeticCapturedApplicationOrigin ArithmeticFusedSelectedQueryCall ArithmeticDomainSyntax.
Module ArithmeticDevelopedProjectedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation source:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation offer:=ArithmeticDevelopedCapturedHistory.offer.
Local Ltac lift m H law:=let z:=fresh in pose proof(m _ H)as z;rewrite law in z;exact z.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H)in field a].
Definition carry G mid v pass n k u T d len X J f (m:mv G J f)(go:offer G mid v pass n k u T d len X):
 offer J(moved f mid)(rn f v)(act f pass)(rn f n)(rn f k)(rn f u)(rn f T)(rn f d)(rn f len)(rename_formula f X).
Proof.
 intros K g y z L p l h more raw live stamp tr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedApplicationOrigin.moved_comp in raw;repeat rewrite rename_term_comp in raw;repeat rewrite rename_term_comp in live;repeat rewrite rename_term_comp in stamp.
 eapply(go K _ y z L p l h(join _ _ _ _ _ m more)raw);[|exact stamp|].
 - erewrite <-ArithmeticFusedSelectedQueryCall.active_control;[exact live|intro j].
   destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];unfold ArithmeticTypedSourceParallelContractum.shared;cbn [nth];unfold act;repeat rewrite rename_term_comp;reflexivity.
 - unfold trace,act in tr|-*;repeat rewrite rename_term_comp in tr;exact tr.
Qed.
Theorem application G e mid len v pass F T A budget r p q root s D C j f a U B c cv d dv x hc ha X (w:paid G e mid len v)
 (fund:derives G(ArithmeticSourceStageConstruction.funded e mid))(b:H.basis G(at_model mid)F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (tables:derives G(ready(dst v)pass))(src:derives G(source(at_model mid)j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))
 (go:offer G mid v pass(s 0)(s 2)(s 3)(pi U B)(r 8)len X):derives G X.
Proof.
 pose(oper:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(mq:=and_left _ _ _ (H.ready b)). pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))).
 eapply(ArithmeticDevelopedClassifiedProduct.formed G(at_model mid)(target F T A)v(Succ(s 0))(s 1)f U B c cv d dv X mq mz(H.inside b)(H.small b)(H.funds b)oper).
 - eapply and_left;eapply and_left;do 2 eapply and_right;exact src.
 - eapply and_left;eapply and_left;do 3 eapply and_right;exact src.
 - field src.
 - field src.
 - intros J g grade m formed.
   pose(ww:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w). pose(bb:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b);rewrite at_model_rename in bb.
   pose proof(m _ oper)as typed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,at_model_rename in typed.
   pose proof(m _ tables)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
   eapply(ArithmeticDevelopedCapturedHistory.run J _ (moved g mid)(rn g len)(rn g v)(act g pass)_ _ _ _ _ _ _ _ _ _ _ (rn g f)(pi(rn g U)(rn g B))grade _ ww
   ltac:(lift m fund ArithmeticSourceStageConstruction.funded_rename)bb(m _ root_n)tb typed formed).
   pose(next:=carry _ _ _ _ _ _ _ _ _ _ _ _ _ m go);rewrite ArithmeticBinaryConstructors.binary_rename in next;exact next.
Qed.
End ArithmeticDevelopedProjectedProduct.
Print Assumptions ArithmeticDevelopedProjectedProduct.application.
