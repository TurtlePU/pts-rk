(** Every older declaration at a reached captured site has an actual target
    lookup and the two direct offsets from its original root classifier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticScopeSerialization
 ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlderStep ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetLambdaPath
 ArithmeticFusedSymbolicDomainPremise ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSite
 ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices
 ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality
 ArithmeticProjectedBinderBudget ArithmeticTermTowerBounds ArithmeticClauseRenaming ArithmeticParallelPassObservation ArithmeticDiscreteOrder
 ArithmeticClauseFormula ArithmeticCapturedBinderRows ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer.
Module ArithmeticFusedPathDeclarationOlder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedPathDeclarationOlderMap.ArithmeticFusedPathDeclarationOlderMap.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition template m Q F n j C D:=M.tracked(up_parameters m Q)(O.up_parameters m F)(up m n)(Var j)(Var C)(Var D).
Lemma eval m Q F n j C D f v (jc:j<m)(cc:C<m)(dc:D<m):val m(template m Q F n j C D)(ren f Var)v=
 M.tracked(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(v j)(v C)(v D).
Proof. unfold val,template;rewrite M.tracked_sub,ArithmeticFusedSymbolicOffsetTemplate.original,ArithmeticFusedSymbolicOffsetTemplate.offset,ArithmeticFusedSymbolicOffsetTemplate.tail.
 assert (at0:forall i,i<m->assign m(ren f Var)v i=v i) by (intros i h;unfold assign;rewrite (proj2(Nat.ltb_lt _ _)h);reflexivity).
 cbn [subst_term];rewrite (at0 _ jc),(at0 _ cc),(at0 _ dc);reflexivity. Qed.
Lemma eval0 m Q F n j C D v (jc:j<m)(cc:C<m)(dc:D<m):val m(template m Q F n j C D)Var v=M.tracked Q F n(v j)(v C)(v D).
Proof. pose proof(eval m Q F n j C D(fun i=>i)v jc cc dc)as h.
 assert (eqQ:rename_parameters(fun i=>i)Q=Q) by (unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert (eqF:O.rename_parameters(fun i=>i)F=F) by (unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F) at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqF,ArithmeticClauseRenaming.term_identity in h;exact h. Qed.
Definition transport G Q F n j C D k E H (cut:derives G(Eq j k))(src:derives G(Eq C E))(dst:derives G(Eq D H))
 (old:derives G(M.tracked Q F n j C D)):derives G(M.tracked Q F n k E H).
Proof. pose(a:=fun i=>nth i[j;C;D]Zero);pose(b:=fun i=>nth i[k;E;H]Zero).
 change (derives G(M.tracked Q F n(b 0)(b 1)(b 2)));rewrite <-(eval0 3 Q F n 0 1 2 b ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply (ArithmeticFusedSymbolicVectorEquality.transport G 3 _ Var a b);[intros [|[|[|i]]] hi;try lia;assumption|];rewrite eval0 by lia;exact old. Qed.

Definition replay G Q F T A budget r n j C D a b u x h
 (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q)))(space:derives G(Le(ext D b)(O.context_bound F)))
 (entry:derives G(row Q n j u a x h b))(old:derives G(M.tracked Q F(r 0)j C D)):
 derives G(M.tracked Q F(r 0)(Succ j)(ext C a)(ext D b)).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 pose(rs:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ i entry).
 pose(sc:=ArithmeticTypingOffsetCarrier.readback_scope G true F n x h b m (and_right _ _ _ rs)).
 pose(cb:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (ArithmeticTypingOffsetModels.scope_original _ _ m)(ArithmeticTypingOffsetModels.target_original _ _ m)
 (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ m)sc).
 exact (ArithmeticFusedPathDeclarationOlderStep.step G Q F T A budget r j C D b a ready small space cb old).
Qed.
Definition hop G Q F T A budget r p q s D a v (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (state:derives G(st Q p q s))(ed:derives G(edge Q p q s a v))(old:derives G(site Q F r(s 0)(s 2)(s 1)D(s 3)))
 (map0:derives G(M.tracked Q F(r 0)(s 2)(s 1)D)):derives G(M.tracked Q F(r 0)(v 2)(v 1)(ext D(v 17))).
Proof.
 pose(link:=and_right _ _ _ ed). pose(subrow:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))))).
 pose(small:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 subrow)).
 pose(win:=ArithmeticFusedSymbolicTargetWindow.extend _ _ _ _ _ _ _ _ state link (and_left _ _ _ (and_right _ _ _ old))).
 pose(bd:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ ed)).
 pose(c:=ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ win (and_left _ _ _ (and_right _ _ _ bd))).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(mm:=and_left _ _ _ alloc).
 pose(bs:=and_left _ _ _ (and_right _ _ _ alloc)).
 assert (space:derives G(Le(ext D(v 17))(O.context_bound F))).
 { eapply transitive;[exact c|eapply transitive;[apply ArithmeticTermTowerBounds.monotone;field ready|eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_context_bound _ _ mm)]]].
   exact (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 128 390 ltac:(lia) G budget)bs). }
 eapply (transport G Q F(r 0)(Succ(s 2))(ext(s 1)a)(ext D(v 17)));[apply symmetry;field link|apply symmetry;field link|apply eq_reflexivity|].
 eapply (ArithmeticFusedSymbolicDomainPremise.observed G Q p true (s 0)(s 2)(s 3)(s 4)a(v 4)(s 6)(s 7)(s 8)(v 17)(v 8)(s 12)(s 13));
 [field ready|apply and_intro;[exact fr|field state]|field link|field link|].
 intros J f x h y go cel _;rewrite M.tracked_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(go _ space)as ss;cbn [rename_formula] in ss;rewrite ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof(go _ map0)as mp;rewrite M.tracked_ren in mp.
 eapply (replay J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f a)(rn f(v 17))(rn f(s 3))x h);[exact rr|exact (go _ small)|exact ss|exact (and_left _ _ _ (and_right _ _ _ cel))|exact mp].
Qed.
Definition itinerary Q F r:=And (ArithmeticFusedSymbolicOffsetTemplate.template 18 Q F r 1 3 2 0 4)(template 18 Q F(r 0)3 2 0).
Definition evidence Q F r s D:=And (site Q F r(s 0)(s 2)(s 1)D(s 3))(M.tracked Q F(r 0)(s 2)(s 1)D).
Lemma value_and m a b env v:val m(And a b)env v=And(val m a env v)(val m b env v). Proof. reflexivity. Qed.
Lemma at_env Q F r f D s:val 18(itinerary Q F r)(ren f Var)(slots D s)=evidence(rename_parameters f Q)(O.rename_parameters f F)(ren f r)s D.
Proof. unfold itinerary,evidence;rewrite value_and,ArithmeticFusedSymbolicOffsetTemplate.eval,eval by lia;reflexivity. Qed.
Lemma at_root Q F r D s:val 18(itinerary Q F r)Var(slots D s)=evidence Q F r s D.
Proof. unfold itinerary,evidence;rewrite value_and,ArithmeticFusedSymbolicOffsetTemplate.eval0,eval0 by lia;reflexivity. Qed.
Theorem travel G Q F T A budget r p q root s D (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(hit:derives G(path Q p q(vertex root(r 1))s D)):
 derives G(M.tracked Q F(r 0)(s 2)(s 1)D).
Proof.
 assert (end0:derives G(evidence Q F r s D)).
 { rewrite <-at_root;eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root(r 1)s D(itinerary Q F r)Var).
 - apply bounded_and;[apply ArithmeticFusedSymbolicOffsetSite.bounded_site|apply M.bounded_tracked].
 - rewrite at_root;apply and_intro;[exact base|eapply (transport G Q F(r 0)Zero(ext(r 1)(r 3))(r 1));[apply symmetry;exact zero_cut|apply symmetry;exact root_ctx|apply eq_reflexivity|
   exact (ArithmeticFusedPathDeclarationOlderStep.initial _ _ _ _ _ _ _ ready)]].
 - exact hit.
 - intros J f z E a v go old ed before;rewrite at_env in before|-*.
   pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
   pose proof(go _ fr)as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
   apply and_intro;[eapply ArithmeticFusedSymbolicOffsetLambdaPath.hop;[exact rr|exact ff|exact old|exact ed|exact (and_left _ _ _ before)]|
   eapply hop;[exact rr|exact ff|exact old|exact ed|exact (and_left _ _ _ before)|exact (and_right _ _ _ before)]]. }
 exact (and_right _ _ _ end0).
Qed.
End ArithmeticFusedPathDeclarationOlder.
Print Assumptions ArithmeticFusedPathDeclarationOlder.travel.
