(** Rebuild the actual returned lambda from the bounded child result.
    Its normalized product in the target supplies both formations and
    their numerical grades. This discharges the retained induction case. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceProductTyping ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticTermTowerBounds ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicLambdaMotive ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPlateauInduction ArithmeticFusedSymbolicPlateauPredicate
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicLambdaReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.link.
Local Abbreviation result:=ArithmeticFusedSymbolicLambdaMotive.result. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let k:=constr:(and_right _ _ _ h) in field k].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition price Q Z:=And (Le (iterate 256 (radius(normal_bound Q)))(syntax_bound Z))(Le (iterate 256 (radius(normal_bound Q)))(normal_bound Z)).
Lemma price_ren Q Z f:rename_formula f (price Q Z)=price (rename_parameters f Q)(rename_parameters f Z).
Proof. unfold price,radius;cbn [rename_formula];rewrite !iterate_rename;reflexivity. Qed.
Definition components_at G Q Z p q (s v:nat->term) a D c ag av bg bv (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(link:derives G (edge Q s v a))(body:derives G (ty Z (Succ(s 0))(xt D(v 17))(v 8)(v 11)))
 (w:derives G (win (normal_bound Q)(s 1)D))(parts:derives G (comp Z (s 0)D(v 17)(v 11)c ag av bg bv)):
 derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 assert (u:derives G (Eq (s 8)(lam (v 17)(v 8)))) by field link.
 assert (z:derives G (Eq (s 11)(pi (v 17)(v 11)))) by field link.
 pose (bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ old). pose (B:=normal_bound Q). pose (L:=radius B).
 assert (d0:derives G (Le D L)) by (eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact w|field bs]).
 assert (room:derives G (Le B L)) by apply increasing.
 assert (t:derives G (ty Z (s 0)D(lam(v 17)(v 8))(pi(v 17)(v 11)))).
 { eapply (ArithmeticCapturedLambdaTyping.term G Z L (s 0)D(v 17)(v 8)(v 11)c ag av bg bv);
 [exact mz|field pay|field pay|eapply transitive;[field bs|exact room]|exact d0|eapply left_equality;[exact u|eapply transitive;[field bs|exact room]]|
 eapply left_equality;[exact z|eapply transitive;[field bs|exact room]]|exact parts|exact body]. }
 pose (ue:=symmetry _ _ _ u). pose (ze:=symmetry _ _ _ z). eapply ArithmeticFactTransport.transport;[|exact t];eqs.
Qed.
Definition components G Q Z p q (s v:nat->term) a D c ag av bg bv (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(link:derives G (edge Q s v a))(child:derives G (result Q Z v))
 (w:derives G (win (normal_bound Q)(s 1)D))(parts:derives G (comp Z (s 0)D(v 17)(v 11)c ag av bg bv)):
 derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (w1:=ArithmeticFusedSymbolicTargetWindow.extend G Q p q s v a D old link w).
 assert (index:derives G (Eq (v 0)(Succ(s 0)))) by field link. pose (ix:=symmetry _ _ _ index).
 pose (ctx:=xt D(v 17)).
 assert (norm:derives G (nf Z (v 0)(v 11))) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;do 4 eapply and_right;exact parts];eqs).
 assert (formed:derives G (ty Z (v 0)ctx(v 11)(sort bg))) by (eapply ArithmeticFactTransport.transport;[|do 6 eapply and_right;exact parts];eqs).
 pose (child0:=ArithmeticFusedSymbolicLambdaMotive.use G Q Z v ctx (sort bg) child w1 norm formed).
 assert (body:derives G (ty Z (Succ(s 0))ctx(v 8)(v 11))) by (eapply ArithmeticFactTransport.transport;[|exact child0];eqs).
 exact (components_at G Q Z p q s v a D c ag av bg bv mz pay old link body w parts).
Qed.
Definition typed G Q Z p q (s v:nat->term) a D C (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(link:derives G (edge Q s v a))(child:derives G (result Q Z v))
 (w:derives G (win (normal_bound Q)(s 1)D))(norm:derives G (nf Z (s 0)(s 11)))(formed:derives G (ty Z (s 0)D(s 11)C)):
 derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 assert (z:derives G (Eq (s 11)(pi(v 17)(v 11)))) by field link.
 assert (nz:derives G (nf Z (s 0)(pi(v 17)(v 11)))) by (eapply ArithmeticFactTransport.transport;[|exact norm];eqs).
 assert (tz:derives G (ty Z (s 0)D(pi(v 17)(v 11))C)) by (eapply ArithmeticFactTransport.transport;[|exact formed];eqs).
 eapply ArithmeticCapturedBinderSources.product;[exact mz|exact nz|exact tz|]. intros J f c cv ag av bg bv m fields;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ pay) as pp;rewrite price_ren in pp.
 pose proof (m _ old) as site;rewrite ArithmeticFusedSymbolicSite.state_ren in site.
 pose proof (m _ link) as edge0;unfold edge in edge0;cbn [rename_formula];cbn [rename_formula] in edge0;rewrite !ArithmeticBinaryConstructors.binary_rename,fact_rename in edge0.
 pose proof (m _ child) as ch;rewrite ArithmeticFusedSymbolicLambdaMotive.moved in ch.
 pose proof (m _ w) as ww;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren in ww.
 eapply (components J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)(ren f v)(rn f a)(rn f D) cv ag av bg bv);
 [exact mm|exact pp|exact site|exact edge0|exact ch|exact ww|field fields].
Qed.
Definition retained G Q Z p q s a v (mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (old:derives G (state Q p q s))(next:derives G (point Q p q s a v))(child:derives G (result Q Z v)):derives G (result Q Z s).
Proof.
 apply ArithmeticFusedSymbolicLambdaMotive.intro;intros J f D C m w norm formed.
 pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ pay) as pp;rewrite price_ren in pp.
 pose proof (m _ old) as site;rewrite ArithmeticFusedSymbolicSite.state_ren in site.
 pose proof (m _ next) as data;rewrite ArithmeticFusedSymbolicSiteStep.point_ren in data.
 pose proof (m _ child) as ch;rewrite ArithmeticFusedSymbolicLambdaMotive.moved in ch.
 exact (typed J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(ren f s)(ren f v)(rn f a)D C mm pp site (and_right _ _ _ data) ch w norm formed).
Qed.
End ArithmeticFusedSymbolicLambdaReturn.
Print Assumptions ArithmeticFusedSymbolicLambdaReturn.retained.
