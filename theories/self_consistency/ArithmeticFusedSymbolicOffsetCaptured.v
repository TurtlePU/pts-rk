(** Carry the offset invariant from the original captured operand all
    the way into the remaining typed judgments. A sorted variable under
    any number of retained lambda and product binders is discharged
    inside the same fixed allocation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypedSourceTransfer
 ArithmeticSourceBinderOffsets ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticCapturedLowerEntry
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetFrontier
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicCapturedRoot ArithmeticFusedSymbolicCapturedTyping
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursivePair ArithmeticTypingRowDescent ArithmeticSourceTypedEndpoint ArithmeticDiscreteOrder.
Module ArithmeticFusedSymbolicOffsetCaptured.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ready:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation limits:=ArithmeticSourceBinderOffsets.limits. Local Abbreviation prepared:=ArithmeticFusedSymbolicOffsetRoot.prepared. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair. Local Abbreviation slots:=ArithmeticFusedSymbolicCapturedRoot.slots.
Local Abbreviation remaining:=ArithmeticFusedSymbolicOffsetFrontier.remaining. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition initial G Q Z F T H budget r t x h y j (room:derives G(limits Q Z budget))(call:derives G(row Q r t x h y j))(made:prepared G Q Z budget r F T H):
 (derives G(ready Q F T H budget r)*derives G(site Q F r(r 0) Zero (xt(r 1)(r 3))(r 1)(r 2)))%type.
Proof.
 destruct made as [all0 [[model resources] map0]]. split.
 - apply and_intro;[field room|apply and_intro;[exact model|apply and_intro;[field all0|apply and_intro;[field room|apply and_intro;[field room|field all0]]]]].
 - apply and_intro;[apply arithmetic,addition_zero|apply and_intro].
   + eapply ArithmeticFusedSymbolicTargetWindow.initial;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
    [r 0;r 1;r 2;r 3]1 (and_left _ _ _ (and_left _ _ _ call))).
   + apply imp_intro;eapply (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _(r 3));apply under.
     apply and_intro;[field all0|apply and_intro;[exact map0|apply and_intro]].
     * eapply (ArithmeticTypedSourceTransfer.auxiliary G Q (dst F T H) ArithmeticNormalizedProgram.Typing _ (and_left _ _ _ resources));exact (and_left _ _ _ (and_left _ _ _ call)).
     * eapply (ArithmeticTypedSourceTransfer.auxiliary G Q (dst F T H) ArithmeticNormalizedProgram.Normal _ (and_left _ _ _ resources));exact (and_right _ _ _ (and_left _ _ _ call)).
Qed.
Definition stage G Q F T A p q (r:nat->term)t x h y j rounds:=forall J f L K,mv G J f->
 derives J (src (rename_parameters f Q)(low(rename_parameters f Q))(Succ(rn f(r 0)))(xt(rn f(r 1))(rn f(r 3)))(rn f t)(rn f(r 4)))->
 derives J (pair (rename_parameters f Q)(ren f p)(ren f q)(rn f(r 0)) Zero (rn f(r 2))(rn f t)(rn f(r 4))(rn f x)(rn f h)(rn f(r 5))
 (rn f y)(rn f j)(rn f(r 6))(rn f rounds)L K)->
 remaining J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(ren f r)(ren f p)(ren f q)
 (slots (rename_parameters f Q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)L K)(rn f(r 1)).
Definition at_allocation G Q Z F T A budget r p q t x h y j rounds L K (room:derives G(limits Q Z budget))(call:derives G(row Q r t x h y j))
 (made:prepared G Q Z budget r F T A)(lp:derives G(frame p))(rp:derives G(frame q))(first:derives G(next p(r 0)t(r 2)L rounds(r 5)))
 (second:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))(methods:stage G Q F T A p q r t x h y j rounds):
 derives G(typed Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 destruct (initial _ _ _ _ _ _ _ _ _ _ _ _ _ room call made) as [cfg root]. destruct made as [begun [[mf resources] map0]].
 pose (small:=and_left _ _ _ resources);pose(paid:=and_right _ _ _ resources).
 eapply (ArithmeticFusedSymbolicOffsetRoot.raised G(dst F T A)Z);[field begun|].
 eapply (ArithmeticFusedSymbolicCapturedTyping.captured G Q (dst F T A)p q r t x h y j rounds L K);[field room|exact mf|exact small|exact paid|exact lp|exact rp|exact call|exact first|exact second|].
 intros J f H S0 move source obs.
 eapply (ArithmeticFusedSymbolicOffsetFrontier.construct J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)
 (slots (rename_parameters f Q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)H S0)(rn f(r 1))).
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply move;exact cfg.
 - pose proof(move _ small) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii;exact ii.
 - pose proof(move _ paid) as bp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in bp;exact bp.
 - rewrite <-ArithmeticParallelPassObservation.frame_rename;apply move;exact lp.
 - pose proof(move _ root) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in rr;exact rr.
 - exact (methods J f H S0 move source obs).
Qed.
Definition captured G Q Z budget r p q t x h y j rounds L K (room:derives G(limits Q Z budget))(call:derives G(row Q r t x h y j))
 (lp:derives G(frame p))(rp:derives G(frame q))(first:derives G(next p(r 0)t(r 2)L rounds(r 5)))
 (second:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))
 (methods:forall J f F T A,mv G J f->prepared J (rename_parameters f Q)(rename_parameters f Z)(rn f budget)(ren f r)F T A->
 stage J (rename_parameters f Q)F T A (ren f p)(ren f q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)):
 derives G(typed Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 eapply (ArithmeticFusedSymbolicOffsetRoot.supply G Q Z budget r t x h y j);[exact room|exact call|].
 intros J f F T A move made;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply (at_allocation J (rename_parameters f Q)(rename_parameters f Z)F T A (rn f budget)(ren f r)(ren f p)(ren f q)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)(rn f L)(rn f K));
 [rewrite <-ArithmeticSourceBinderOffsets.limits_ren;apply move;exact room|pose proof(move _ call) as rr;rewrite ArithmeticCapturedLowerEntry.row_ren in rr;exact rr|exact made|
 rewrite <-ArithmeticParallelPassObservation.frame_rename;apply move;exact lp|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply move;exact rp|
 pose proof(move _ first) as a0;rewrite ArithmeticTypedSourceParallelContractum.next_rename in a0;exact a0|
 pose proof(move _ second) as b0;rewrite ArithmeticTypedSourceParallelContractum.next_rename in b0;exact b0|exact (methods J f F T A move made)].
Qed.
End ArithmeticFusedSymbolicOffsetCaptured.
Print Assumptions ArithmeticFusedSymbolicOffsetCaptured.captured.
