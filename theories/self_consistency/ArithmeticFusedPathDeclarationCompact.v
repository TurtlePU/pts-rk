(** Build the compact map at every reached retained-lambda site, over the
    original caller data. The path carries a raw target context and scope;
    its map can be opened regardless of the checker used for target typing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticClauseRenaming ArithmeticTypingOffsetParameters
 ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicVectorEquality ArithmeticFusedSymbolicVectorClock
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices
 ArithmeticFusedPathDeclarationCompactStep ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicTargetWindow ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicDomainPremise ArithmeticFusedSymbolicSortedChildren ArithmeticTypedEnvironmentSyntax ArithmeticDiscreteOrder ArithmeticNormalizedProgram
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticPairEnvelope ArithmeticSourceModelWitnesses ArithmeticTypedSourcePackets.
Module ArithmeticFusedPathDeclarationCompact.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation pt:=ArithmeticFusedPathDeclarationCompactStep.point. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Definition track Q F n k C D u:=And(win(normal_bound Q)C D)(pt Q F n k C D u).
Lemma track_sub Q F n k C D u f:subst_formula f(track Q F n k C D u)=track(subst_parameters f Q)(O.subst_parameters f F)(subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold track;cbn [subst_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_sub,ArithmeticFusedPathDeclarationCompactStep.point_sub;reflexivity. Qed.
Lemma track_ren Q F n k C D u f:rename_formula f(track Q F n k C D u)=track(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold track;cbn [rename_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationCompactStep.point_ren;reflexivity. Qed.
Lemma bounded_track Q F n k C D u:bounded(track Q F n k C D u).
Proof. apply bounded_and;[unfold win,ArithmeticPairEnvelope.envelope;constructor|apply ArithmeticFusedPathDeclarationCompactStep.bounded]. Qed.
Definition template m Q F n j C D u:=track(up_parameters m Q)(O.up_parameters m F)(Var n)(Var j)(Var C)(Var D)(Var u).
Lemma eval m Q F n j C D u f v (a:n<m)(b:j<m)(c:C<m)(d:D<m)(e:u<m):
 val m(template m Q F n j C D u)(ren f Var)v=track(rename_parameters f Q)(O.rename_parameters f F)(v n)(v j)(v C)(v D)(v u).
Proof.
 unfold val,template;rewrite track_sub,ArithmeticFusedSymbolicOffsetTemplate.original,ArithmeticFusedSymbolicOffsetTemplate.offset.
 assert(at0:forall i,i<m->assign m(ren f Var)v i=v i)by(intros i lt0;unfold assign;rewrite(proj2(Nat.ltb_lt _ _)lt0);reflexivity).
 cbn [subst_term];rewrite(at0 _ a),(at0 _ b),(at0 _ c),(at0 _ d),(at0 _ e);reflexivity.
Qed.
Lemma eval0 m Q F n j C D u v (a:n<m)(b:j<m)(c:C<m)(d:D<m)(e:u<m):
 val m(template m Q F n j C D u)Var v=track Q F(v n)(v j)(v C)(v D)(v u).
Proof.
 pose proof(eval m Q F n j C D u(fun i=>i)v a b c d e)as h.
 assert(eqQ:rename_parameters(fun i=>i)Q=Q)by(unfold rename_parameters;rewrite <-(map_parameters_identity Q)at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert(eqF:O.rename_parameters(fun i=>i)F=F)by(unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F)at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqF in h;exact h.
Qed.
Definition transport G Q F n k C D u n1 k1 C1 D1 u1 (en:derives G(Eq n n1))(ek:derives G(Eq k k1))(ec:derives G(Eq C C1))(ed:derives G(Eq D D1))(eu:derives G(Eq u u1))
 (data:derives G(track Q F n k C D u)):derives G(track Q F n1 k1 C1 D1 u1).
Proof.
 pose(a:=fun i=>nth i[n;k;C;D;u]Zero);pose(b:=fun i=>nth i[n1;k1;C1;D1;u1]Zero).
 change(derives G(track Q F(b 0)(b 1)(b 2)(b 3)(b 4))). rewrite <-(eval0 5 Q F 0 1 2 3 4 b ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply(ArithmeticFusedSymbolicVectorEquality.transport G 5 _ Var a b);[intros [|[|[|[|[|i]]]]] hi;try lia;assumption|rewrite eval0 by lia;exact data].
Qed.
Definition annotated G Q F T A budget r p q s D a v g (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))(old:derives G(st Q p q s))(ed:derives G(edge Q p q s a v))
 (point:derives G(track Q F(s 0)(s 2)(s 1)D(s 3)))(decl:derives G(ty Q(Succ(s 0))(s 1)a g)):
 derives G(track Q F(Succ(s 0))(Succ(s 2))(ext(s 1)a)(ext D(v 17))(v 3)).
Proof.
 pose(link:=and_right _ _ _ ed). pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ ed)).
 assert(n:derives G(Eq(v 0)(Succ(s 0))))by field link. assert(c:derives G(Eq(v 1)(ext(s 1)a)))by field link.
 assert(bn:derives G(Le(Succ(s 0))(normal_bound Q)))by(eapply left_equality;[exact n|field bounds]).
 assert(bc:derives G(Le(ext(s 1)a)(normal_bound Q)))by(eapply left_equality;[exact c|field bounds]).
 assert(sh:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Shift[Zero;s 3;v 3]))by field link.
 eapply(ArithmeticFusedSymbolicDomainPremise.observed G Q p true(s 0)(s 2)(s 3)(s 4)a(v 4)(s 6)(s 7)(s 8)(v 17)(v 8)(s 12)(s 13));
 [field ready|apply and_intro;[exact fr|field old]|field link|field link|].
 intros J f raw h L m cell _;rewrite track_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose(P:=rename_parameters f Q);pose(y:=ren f s).
 pose proof(m _ point)as pt0;rewrite track_ren in pt0.
 pose(op:=and_left _ _ _ (and_right _ _ _ cell)).
 pose(bound:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[rn f(s 0);raw;h;rn f(v 17)]3(and_right _ _ _ op))).
 pose(w:=ArithmeticFusedSymbolicSortedChildren.extend_window J(normal_bound P)(y 1)(rn f D)(rn f a)(rn f(v 17))(and_left _ _ _ pt0)bound).
 apply and_intro;[exact w|]. eapply(ArithmeticFusedPathDeclarationCompactStep.grow J P(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(y 0)(y 2)(y 1)(rn f D)(y 3)(rn f a)(rn f(v 17))raw h(rn f(v 3))(rn f g));
 [take m ready ArithmeticFusedSymbolicOffsetSite.config_ren|exact(and_right _ _ _ pt0)| |take m decl ArithmeticTypedEnvironmentSyntax.typing_rename].
 apply and_intro;[exact(m _ bn)|apply and_intro;[pose proof(m _ bc)as cc;cbn [rename_formula]in cc;rewrite ArithmeticBinaryConstructors.binary_rename in cc;exact cc|apply and_intro;[exact w|apply and_intro;[exact op|take m sh fact_rename]]]].
Qed.
Definition hop G Q F T A budget r p q s D a v (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))(old:derives G(st Q p q s))(ed:derives G(edge Q p q s a v))
 (point:derives G(track Q F(s 0)(s 2)(s 1)D(s 3))):derives G(track Q F(v 0)(v 2)(v 1)(ext D(v 17))(v 3)).
Proof.
 pose(link:=and_right _ _ _ ed). eapply(transport G Q F(Succ(s 0))(Succ(s 2))(ext(s 1)a)(ext D(v 17))(v 3));
 [apply symmetry;field link|apply symmetry;field link|apply symmetry;field link|apply eq_reflexivity|apply eq_reflexivity|].
 eapply(ArithmeticFusedSymbolicDomainPremise.selected G Q s p q a v);[field ready|exact old|exact link|].
 intros J f grade m decl;rewrite track_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply(annotated J(rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f s)(rn f D)(rn f a)(ren f v)(unary TSort grade)).
 - take m ready ArithmeticFusedSymbolicOffsetSite.config_ren.
 - take m fr ArithmeticParallelPassObservation.frame_rename.
 - take m old ArithmeticFusedSymbolicSite.state_ren.
 - take m ed ArithmeticFusedSymbolicSiteStep.point_ren.
 - take m point track_ren.
 - exact(and_left _ _ _ (and_left _ _ _ decl)).
Qed.
Definition travel G Q F T A budget r p q root D0 s D (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (base:derives G(track Q F(root 0)(root 2)(root 1)D0(root 3)))(hit:derives G(path Q p q(vertex root D0)s D)):derives G(pt Q F(s 0)(s 2)(s 1)D(s 3)).
Proof.
 pose(t:=template 18 Q F 1 3 2 0 4).
 assert(data:derives G(val 18 t Var(slots D s))).
 {eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D t Var);[apply bounded_track|unfold t;rewrite eval0 by lia;exact base|exact hit|].
 intros J f z E a w m old ed before;unfold t in before|-*;rewrite eval in before|-* by lia.
 eapply(hop J(rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)z E a w);
 [take m ready ArithmeticFusedSymbolicOffsetSite.config_ren|take m fr ArithmeticParallelPassObservation.frame_rename|exact old|exact ed|exact before]. }
 unfold t in data;rewrite eval0 in data by lia;exact(and_right _ _ _ data).
Qed.
Theorem root G Q F T A budget (r p q root0 s:nat->term)D (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (window:derives G(win(normal_bound Q)(root0 1)(r 1)))(n:derives G(Eq(r 0)(root0 0)))(k:derives G(Eq Zero(root0 2)))(u:derives G(Eq(r 2)(root0 3)))
 (hit:derives G(path Q p q(vertex root0(r 1))s D)):derives G(ArithmeticFusedSymbolicDeclarationMap.mapped Q F(s 0)(s 2)(s 3)(s 1)D).
Proof.
 pose(b:=ArithmeticFusedPathDeclarationCompactStep.initial G Q F T A budget r(root0 1)ready).
 assert(initial:derives G(track Q F(root0 0)(root0 2)(root0 1)(r 1)(root0 3)))by
 (eapply(transport G Q F(r 0)Zero(root0 1)(r 1)(r 2));[exact n|exact k|apply eq_reflexivity|apply eq_reflexivity|exact u|apply and_intro;assumption]).
 pose(value:=travel G Q F T A budget r p q root0(r 1)s D ready fr initial hit);field value.
Qed.
End ArithmeticFusedPathDeclarationCompact.
Print Assumptions ArithmeticFusedPathDeclarationCompact.root.
