(** Every reachable retained lambda preserves the original operand
    weakening and sorted lookup map at its own physical target context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetTemplate
 ArithmeticFusedSymbolicOffsetBinder ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticParallelPassObservation ArithmeticCapturedBinderRead ArithmeticFusedSymbolicRecursiveBinder.
Module ArithmeticFusedSymbolicOffsetLambdaPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation at0:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition hop G Q F T A budget r p q s D a v (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (old:derives G(st Q p q s))(step:derives G(edge Q p q s a v))(start:derives G(at0 Q F r (s 0)(s 2)(s 1)D(s 3))):
 derives G(at0 Q F r (v 0)(v 2)(v 1)(ext D(v 17))(v 3)).
Proof.
 pose (ed:=and_right _ _ _ step);pose(kid:=and_left _ _ _ step);pose(bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ kid).
 assert (n:derives G (Eq(v 0)(Succ(s 0)))) by field ed. assert (c:derives G (Eq(v 1)(ext(s 1)a))) by field ed.
 assert (k:derives G (Eq(v 2)(Succ(s 2)))) by field ed.
 eapply (ArithmeticFusedSymbolicOffsetTemplate.transport G Q F r (Succ(s 0))(Succ(s 2))(ext(s 1)a)(ext D(v 17))(v 3));
 [apply symmetry;exact n|apply symmetry;exact k|apply symmetry;exact c|apply eq_reflexivity|apply eq_reflexivity|].
 eapply (ArithmeticFusedSymbolicOffsetBinder.observed G Q F T A budget r true p (s 0)(s 2)(s 1)D(s 3)(s 4)a(v 4)(s 6)(s 7)(s 8)(v 17)(v 8)(s 12)(s 13)(v 3));
 [exact ready|exact start|eapply left_equality;[exact n|field bs]|eapply left_equality;[exact c|field bs]|field ed|apply and_intro;[exact fr|field old]|field ed|field ed].
Qed.
Definition travel G Q F T A budget r p q root D0 s D (ready:derives G (cfg Q F T A budget r))(fr:derives G (frame p))
 (base:derives G (at0 Q F r (root 0)(root 2)(root 1)D0(root 3)))(hit:derives G(path Q p q (vertex root D0)s D)):
 derives G(at0 Q F r (s 0)(s 2)(s 1)D(s 3)).
Proof.
 pose (formula:=ArithmeticFusedSymbolicOffsetTemplate.template 18 Q F r 1 3 2 0 4).
 change (derives G(at0 Q F r (slots D s 1)(slots D s 3)(slots D s 2)(slots D s 0)(slots D s 4))).
 rewrite <-(ArithmeticFusedSymbolicOffsetTemplate.eval0 18 1 3 2 0 4 Q F r (slots D s) ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D formula Var);[apply ArithmeticFusedSymbolicOffsetSite.bounded_site|unfold formula;rewrite ArithmeticFusedSymbolicOffsetTemplate.eval0 by lia;exact base|exact hit|].
 intros J f z E a v m old ed before;unfold formula in before|-*;rewrite ArithmeticFusedSymbolicOffsetTemplate.eval in before|-* by lia.
 eapply (hop J (rename_parameters f Q)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)z E a v);
 [rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply m;exact ready|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact fr|exact old|exact ed|exact before].
Qed.
End ArithmeticFusedSymbolicOffsetLambdaPath.
Print Assumptions ArithmeticFusedSymbolicOffsetLambdaPath.travel.
