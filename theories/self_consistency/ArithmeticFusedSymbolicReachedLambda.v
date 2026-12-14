(** The normalized lambda constructor follows the specific reachable
    extended target context to its child. Only the stopping case remains
    as an input to the subsequent bounded induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceProductTyping ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticTermTowerBounds ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicLambdaMotive ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicReachedMotive ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteReach ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPlateauInduction ArithmeticFusedSymbolicPlateauPredicate
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicReachedLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.link.
Local Abbreviation result:=ArithmeticFusedSymbolicReachedMotive.result. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let k:=constr:(and_right _ _ _ h) in field k].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation price_ren:=ArithmeticFusedSymbolicLambdaReturn.price_ren.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Definition typed G Q Z p q root (s v:nat->term) a D C (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(next:derives G (point Q p q s a v))(child:derives G (result Q Z p q root v))(hit:derives G (path Q p q root s D))
 (w:derives G (win (normal_bound Q)(s 1)D))(norm:derives G (nf Z (s 0)(s 11)))(formed:derives G (ty Z (s 0)D(s 11)C)):
 derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (link:=and_right _ _ _ next).
 pose (childhit:=ArithmeticFusedSymbolicSiteReach.extend _ _ _ _ _ _ _ _ _ old w next hit).
 assert (z:derives G (Eq (s 11)(pi(v 17)(v 11)))) by field link.
 assert (nz:derives G (nf Z (s 0)(pi(v 17)(v 11)))) by (eapply ArithmeticFactTransport.transport;[|exact norm];eqs).
 assert (tz:derives G (ty Z (s 0)D(pi(v 17)(v 11))C)) by (eapply ArithmeticFactTransport.transport;[|exact formed];eqs).
 eapply ArithmeticCapturedBinderSources.product;[exact mz|exact nz|exact tz|]. intros J f c cv ag av bg bv m fields;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ pay) as pp;rewrite price_ren in pp.
 pose proof (m _ old) as site;rewrite ArithmeticFusedSymbolicSite.state_ren in site.
 pose proof (m _ link) as edge0;unfold edge in edge0;cbn [rename_formula];cbn [rename_formula] in edge0;rewrite !ArithmeticBinaryConstructors.binary_rename,fact_rename in edge0.
 pose proof (m _ child) as ch;rewrite ArithmeticFusedSymbolicReachedMotive.moved in ch.
 pose proof (m _ w) as ww;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren in ww.
 pose proof (m _ childhit) as hit0;rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticBinaryConstructors.binary_rename in hit0.
 eapply (ArithmeticFusedSymbolicLambdaReturn.components_at J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)(ren f v)(rn f a)(rn f D) cv ag av bg bv);
 [exact mm|exact pp|exact site|exact edge0| |exact ww|field fields].
 pose (Q1:=rename_parameters f Q). pose (Z1:=rename_parameters f Z). pose (v1:=ren f v). pose (s1:=ren f s). pose (context1:=xt (rn f D)(v1 17)).
 pose (parts:=and_right _ _ _ (and_right _ _ _ fields)).
 assert (ix:derives J (Eq (v1 0)(Succ(s1 0)))) by field edge0.
 assert (norm1:derives J (nf Z1 (v1 0)(v1 11))) by (pose (i0:=symmetry _ _ _ ix);eapply ArithmeticFactTransport.transport;[|eapply and_left;do 4 eapply and_right;exact parts];eqs).
 assert (form1:derives J (ty Z1 (v1 0)context1(v1 11)(sort bg))) by (pose (i0:=symmetry _ _ _ ix);eapply ArithmeticFactTransport.transport;[|do 6 eapply and_right;exact parts];eqs).
 pose (w1:=ArithmeticFusedSymbolicTargetWindow.extend J Q1 (ren f p)(ren f q)s1 v1 (rn f a)(rn f D) site edge0 ww).
 pose (body:=ArithmeticFusedSymbolicReachedMotive.use J Q1 Z1 (ren f p)(ren f q)(rn f root)v1 context1 (sort bg) ch hit0 w1 norm1 form1).
 eapply ArithmeticFactTransport.transport;[|exact body];eqs.
Qed.
Definition retained G Q Z p q root s a v (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(next:derives G (point Q p q s a v))(child:derives G (result Q Z p q root v)):derives G (result Q Z p q root s).
Proof.
 apply ArithmeticFusedSymbolicReachedMotive.intro;intros J f D C m hit w norm formed.
 pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ pay) as pp;rewrite price_ren in pp.
 pose proof (m _ old) as site;rewrite ArithmeticFusedSymbolicSite.state_ren in site.
 pose proof (m _ next) as data;rewrite ArithmeticFusedSymbolicSiteStep.point_ren in data.
 pose proof (m _ child) as ch;rewrite ArithmeticFusedSymbolicReachedMotive.moved in ch.
 exact (typed J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)(ren f s)(ren f v)(rn f a)D C mm pp site data ch hit w norm formed).
Qed.
Definition stopped G Q Z p q root:=forall J f s,mv G J f->derives J (state (rename_parameters f Q)(ren f p)(ren f q)s)->
 derives J (Not(ArithmeticTypedEnvironmentSyntax.lambda(s 4)))->derives J (result (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s).
Definition close G Q Z p q root s (mq:derives G (conditions Q))(mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (lp:derives G (ArithmeticParallelPassObservation.frame p))(rp:derives G (ArithmeticParallelPassObservation.frame q))
 (base:stopped G Q Z p q root)(site:derives G (state Q p q s)):derives G (result Q Z p q root s).
Proof.
 rewrite <-ArithmeticFusedSymbolicReachedMotive.evaluate.
 eapply ArithmeticFusedSymbolicPlateauInduction.result;[exact mq|exact lp|exact rp|apply ArithmeticFusedSymbolicReachedMotive.template_bounded| |exact site].
 constructor.
 - intros J f t m sv n;rewrite ArithmeticFusedSymbolicReachedMotive.moved_evaluate;exact (base J f t m sv n).
 - intros J f t a v m old ed ih;rewrite ArithmeticFusedSymbolicReachedMotive.moved_evaluate in ih|-*.
   pose proof (m _ mz) as zz;rewrite conditions_rename in zz. pose proof (m _ pay) as pp;rewrite price_ren in pp.
   exact (retained _ _ _ _ _ _ _ _ _ zz pp old ed ih).
Qed.
End ArithmeticFusedSymbolicReachedLambda.
Print Assumptions ArithmeticFusedSymbolicReachedLambda.retained.
Print Assumptions ArithmeticFusedSymbolicReachedLambda.close.
