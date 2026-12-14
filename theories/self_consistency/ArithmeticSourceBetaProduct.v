(** Reduce literal product-body beta re-entry to the two actual component
    histories. Their source sorts are fixed by the original product, and
    the target body is typed in the extension by the observed domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticBoundedDigits
 ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticVariableIndexObservation ArithmeticSourceBetaOuterVariable
 ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaSort ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticSourceBinderTrip ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticBetaProductTyping ArithmeticSourceBetaLeafCases ArithmeticTypedSourceProductTyping ArithmeticSelectedCodomainLeaves ArithmeticFactTransport
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticSourceBinderPass ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax ArithmeticTypedSourceParallelContractum.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBetaProductClassifier ArithmeticProductEndpointTyping ArithmeticProductResidualHistories ArithmeticFusedCompactVariableOrigin
 ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticDiscreteOrder ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation
 ArithmeticSourceTypedEndpoint ArithmeticFusedZeroFrameWitnesses ArithmeticGreedyProductProjection ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBetaCommonRoom.
Module ArithmeticSourceBetaProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation components:=ArithmeticTypedSourceProductTyping.components.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation source_node:=ArithmeticProductResidualHistories.branches.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation frame0:=ArithmeticParallelPassObservation.frame.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticParallelPassBounds.raw ArithmeticParallelPassBounds.runs.
Definition children:=forall G e a b c r d i k w p wa wc wt wx v q j h u z A B sc sv ca av cb bv p0 lift d0 e0 left right lh rh,
 obs G e a b c r d i k w p wa wc wt wx v q j h u z->
 derives G (Eq (wt 7) (Pi A B))->derives G (Eq (wc 7)(srt sc))->derives G (raw (at_model w) Natural [sc;sv])->
 derives G (components (at_model w) (Succ (p 2))(extend (p 3)(wa 7)) A B sv ca av cb bv)->
 derives G (frame0 p0)->derives G (source_node (share v q 2)(share v q 1) p0 (p 2) Zero (wx 7) A B u (p 12) lift d0 e0 left right lh rh)->
 derives G (And (typed (at_model b)(p 2)(p 3) left (srt ca)) (typed (at_model b)(Succ(p 2))(extend (p 3) left) right (srt cb))).
Definition finish G e a b c r d i k w p wa wc wt wx v q j h u z A B sc sv ca av cb bv p0 lift d0 e0 left right lh rh
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (N:derives G (raw (at_model w) Natural [sc;sv])) (Z0:derives G (And (Eq z (srt sc)) (sorted (at_model b)(p 2)(p 3) z (p 13))))
 (C:derives G (components (at_model w) (Succ (p 2))(extend (p 3)(wa 7)) A B sv ca av cb bv))
 (S0:derives G (source_node (share v q 2)(share v q 1) p0 (p 2) Zero (wx 7) A B u (p 12) lift d0 e0 left right lh rh))
 (typed0:derives G (And (typed (at_model b)(p 2)(p 3) left (srt ca))(typed (at_model b)(Succ(p 2))(extend (p 3) left) right (srt cb)))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [mp mq inc sw nw bs bn nn dd].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as ends.
 eapply (ArithmeticProductEndpointTyping.join G (at_model w) (at_model b) v (p 2)(p 3) u z (p 13) left right ca av cb bv sc sv);
 [exact mq|exact inc|exact sw|exact bs|exact bn|exact nn|exact dd|get ends|..].
 - eapply and_left;do 3 eapply and_right;exact S0.
 - eapply and_left;exact Z0.
 - eapply and_right;exact Z0.
 - eapply and_left;exact typed0.
 - eapply and_right;exact typed0.
 - get C.
 - get C.
 - exact N.
 - get C.
Qed.
Local Ltac obs_move G m O:=constr:(ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
Local Ltac eq_move m E rule:=let xx:=fresh in pose proof (m _ E) as xx;cbn [rename_formula] in xx;rewrite rule in xx;exact xx.
Local Ltac sort_move m Z:=let zz:=fresh in pose proof (m _ Z) as zz;unfold sorted in zz;cbn [rename_formula] in zz;rewrite !ArithmeticArgumentPruning.unary_rename,typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename in zz;rewrite ?ArithmeticArgumentPruning.unary_rename in zz;exact zz.
Definition with_grades (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A B sc sv ca av cb bv
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (E:derives G (Eq (wt 7)(Pi A B))) (EC:derives G (Eq (wc 7)(srt sc)))
 (N:derives G (raw (at_model w) Natural [sc;sv])) (Z0:derives G (And (Eq z (srt sc)) (sorted (at_model b)(p 2)(p 3) z (p 13))))
 (C:derives G (components (at_model w) (Succ (p 2))(extend (p 3)(wa 7)) A B sv ca av cb bv)):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof O as copy0;destruct copy0 as [basis guard digit fr subj cl].
 eapply (ArithmeticProductResidualHistories.next G (share v q) (p 2)(wt 7) A B (wx 7) u (p 12) j);[exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr)|exact E|eapply and_right;exact subj|].
 intros J f p0 lift d0 e0 left right lh rh m fp S0;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 assert (cg:derives J (components (at_model (moved f w)) (Succ (rn f (p 2)))(extend (rn f (p 3))(rn f (wa 7))) (rn f A)(rn f B)(rn f sv)(rn f ca)(rn f av)(rn f cb)(rn f bv))).
 { pose proof (m _ C) as xx;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename,at_model_rename in xx;exact xx. }
 assert (nc:derives J (raw (at_model (moved f w)) Natural [rn f sc;rn f sv])) by (pose proof (m _ N) as xx;rewrite fact_rename in xx;exact xx).
 cbn [ArithmeticTypedSourceParallelContractum.shared List.nth] in S0;rewrite ArithmeticParallelPassBounds.raw_rename in S0.
 assert (ty0:=step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B)(rn f sc)(rn f sv)(rn f ca)(rn f av)(rn f cb)(rn f bv)
 p0 lift d0 e0 left right lh rh child ltac:(eq_move m E ArithmeticBinaryConstructors.binary_rename) ltac:(eq_move m EC ArithmeticArgumentPruning.unary_rename) nc cg fp S0).
 eapply (finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B)(rn f sc)(rn f sv)(rn f ca)(rn f av)(rn f cb)(rn f bv) p0 lift d0 e0 left right lh rh child nc);[sort_move m Z0|exact cg|exact S0|exact ty0].
Qed.
Definition at_sort (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A B sc sv
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (E:derives G (Eq (wt 7)(Pi A B))) (EC:derives G (Eq (wc 7)(srt sc)))
 (N:derives G (raw (at_model w) Natural [sc;sv])) (Z0:derives G (And (Eq z (srt sc)) (sorted (at_model b)(p 2)(p 3) z (p 13)))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof O as copy0;destruct copy0 as [[tr o bg rr da dc dt dx] guard digit fr subj cl];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as bt.
 assert (t0:derives G (typing P (Succ(p 2))(extend (p 3)(wa 7))(Pi A B)(wc 7))) by (eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.typed;exact bt];repeat first [split|exact tt|exact E|apply eq_reflexivity]).
 assert (nf:derives G (norm P (Succ(p 2))(Pi A B))) by (eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.normal_value;exact bt];repeat first [split|exact tt|exact E|apply eq_reflexivity]).
 eapply ArithmeticBetaProductTyping.at_sort;[exact M|exact nf|exact t0|exact EC|exact N|];intros J f ca av cb bv m cg;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 eapply (with_grades step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B)(rn f sc)(rn f sv) ca av cb bv child).
 - eq_move m E ArithmeticBinaryConstructors.binary_rename.
 - eq_move m EC ArithmeticArgumentPruning.unary_rename.
 - pose proof (m _ N) as xx;rewrite fact_rename in xx;exact xx.
 - sort_move m Z0.
 - rewrite ArithmeticBinaryConstructors.binary_rename in cg;exact cg.
Qed.
Theorem product (step:children) G e a b c r d i k w p wa wc wt wx v q j h u z A B (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(Pi A B))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticSourceBetaProductClassifier.observe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B _ O E);intros J f sc sv m ec nc zz;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 let X:=obs_move G m O in pose proof X as child.
 eapply (at_sort step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B) sc sv child);[eq_move m E ArithmeticBinaryConstructors.binary_rename|exact ec|exact nc|exact zz].
Qed.
End ArithmeticSourceBetaProduct.
Print Assumptions ArithmeticSourceBetaProduct.product.
