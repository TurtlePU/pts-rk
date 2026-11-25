(** For an original captured substitution with both recorded residual
    observations, arbitrary consecutive lambdas and full product subtrees
    reduce to variable and application cases at actual reachable sites. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticSourceTypedEndpoint ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation
 ArithmeticCapturedLowerEntry ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursivePair ArithmeticTypingRowDescent
 ArithmeticFusedSymbolicCapturedRoot ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicLambdaReturn.
Module ArithmeticFusedSymbolicCapturedTyping.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair. Local Abbreviation root:=ArithmeticFusedSymbolicCapturedRoot.root.
Local Abbreviation methods:=ArithmeticFusedSymbolicCapturedFrontier.methods. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Definition captured G Q Z p q s t x h y j r L C (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))
 (pay:derives G (price Q Z))(lp:derives G (frame p))(rp:derives G (frame q))(call:derives G (ArithmeticCapturedLowerEntry.row Q s t x h y j))
 (first:derives G (next p (s 0)t(s 2)L r(s 5)))(second:derives G (next q (s 0)(s 4)(s 2)C r(s 6)))
 (remaining:forall J f H K,mv G J f->
 derives J (src (rename_parameters f Q)(low(rename_parameters f Q))(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f t)(rn f(s 4)))->
 derives J (pair (rename_parameters f Q)(ren f p)(ren f q)(rn f(s 0)) Zero (rn f(s 2))(rn f t)(rn f(s 4))(rn f x)(rn f h)(rn f(s 5))
 (rn f y)(rn f j)(rn f(s 6))(rn f r)H K)->methods J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)
 (root (rename_parameters f Q)(ren f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f r)H K)):
 derives G (ArithmeticSourceTypedEndpoint.typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply ArithmeticFusedSymbolicCapturedRoot.captured;[exact mq|exact mz|exact incl|exact pay|exact lp|exact rp|exact call|exact first|exact second|].
 intros J f H K m source observations;eapply ArithmeticFusedSymbolicCapturedFrontier.stopped;
 [rewrite <-conditions_rename;apply m;exact mq|rewrite <-conditions_rename;apply m;exact mz|rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl|
 rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact lp|exact (remaining J f H K m source observations)].
Qed.
End ArithmeticFusedSymbolicCapturedTyping.
Print Assumptions ArithmeticFusedSymbolicCapturedTyping.captured.
