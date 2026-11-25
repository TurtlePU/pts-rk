(** Start the reachable-site induction at the original captured substitution.
    Both paired history codes come from the actual subject and classifier
    observations. The target context is the original caller context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedLowerEntry ArithmeticFusedSymbolicRecursiveSeed ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursivePair
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteReach ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicReachedMotive
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicReachedLambda ArithmeticSourceTypedEndpoint ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticDiscreteOrder.
Module ArithmeticFusedSymbolicCapturedRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation stopped:=ArithmeticFusedSymbolicReachedLambda.stopped. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition slots Q (s:nat->term)t x h y j r H K i:=nth i [s 0;xt (s 1)(s 3);Zero;s 2;t;s 4;x;h;s 5;y;j;s 6;r;H;K;low Q;s 9] Zero.
Definition root Q s t x h y j r H K:=vertex (slots Q s t x h y j r H K)(s 1).
Definition at_root G Q Z p q s t x h y j r H K (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))
 (pay:derives G (price Q Z))(lp:derives G (frame p))(rp:derives G (frame q))(call:derives G (row Q s t x h y j))
 (subject:derives G (src Q (low Q)(Succ(s 0))(xt(s 1)(s 3)) t(s 4)))
 (histories:derives G (pair Q p q (s 0) Zero (s 2)t(s 4)x h(s 5)y j(s 6)r H K))
 (base:stopped G Q Z p q (root Q s t x h y j r H K)):derives G (typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 pose (v:=slots Q s t x h y j r H K).
 assert (actual:derives G (state Q p q v)).
 { apply ArithmeticFusedSymbolicSite.pack;[apply reflexive|exact subject|eapply ArithmeticFusedSymbolicRecursiveTyping.initial;[exact mq|field call]|exact histories]. }
 pose (classifier:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ call))))).
 pose (form:=and_left _ _ _ classifier). pose (norm:=and_right _ _ _ classifier).
 pose (formZ:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Typing _ incl form).
 pose (normZ:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Normal _ incl norm).
 assert (w:derives G (ArithmeticFusedSymbolicTargetWindow.window (normal_bound Q)(v 1)(s 1))).
 { apply ArithmeticFusedSymbolicTargetWindow.initial;exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [s 0;s 1;s 6;srt(s 9)] 1 form)). }
 pose (hit:=ArithmeticFusedSymbolicSiteReach.root _ _ _ _ v (s 1) actual w).
 pose (result:=ArithmeticFusedSymbolicReachedLambda.close G Q Z p q (root Q s t x h y j r H K)v mq mz pay lp rp base actual).
 apply and_intro;[exact (ArithmeticFusedSymbolicReachedMotive.use G Q Z p q (root Q s t x h y j r H K)v (s 1)(srt(s 9)) result hit w normZ formZ)|].
 apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ incl);field call|apply and_intro;[exact formZ|exact normZ]].
Qed.
Definition captured G Q Z p q s t x h y j r L C (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))
 (pay:derives G (price Q Z))(lp:derives G (frame p))(rp:derives G (frame q))(call:derives G (row Q s t x h y j))
 (first:derives G (next p (s 0)t(s 2)L r(s 5)))(second:derives G (next q (s 0)(s 4)(s 2)C r(s 6)))
 (base:forall J f H K,mv G J f->
 derives J (src (rename_parameters f Q)(low (rename_parameters f Q))(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f t)(rn f(s 4)))->
 derives J (pair (rename_parameters f Q)(ren f p)(ren f q)(rn f(s 0)) Zero (rn f(s 2))(rn f t)(rn f(s 4))(rn f x)(rn f h)(rn f(s 5))
 (rn f y)(rn f j)(rn f(s 6))(rn f r)H K)->stopped J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)
 (root (rename_parameters f Q)(ren f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f r)H K)):
 derives G (typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply ArithmeticFusedSymbolicRecursiveSeed.captured;[exact mq|exact lp|exact rp|exact call|exact first|exact second|].
 intros J f H K m earlier observations;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply (at_root J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f r)H K).
 - rewrite <-conditions_rename;apply m;exact mq.
 - rewrite <-conditions_rename;apply m;exact mz.
 - rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply m;exact incl.
 - rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply m;exact pay.
 - rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact lp.
 - rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact rp.
 - pose proof (m _ call) as raw;rewrite ArithmeticCapturedLowerEntry.row_ren in raw;exact raw.
 - exact earlier.
 - exact observations.
 - exact (base J f H K m earlier observations).
Qed.
End ArithmeticFusedSymbolicCapturedRoot.
Print Assumptions ArithmeticFusedSymbolicCapturedRoot.captured.
